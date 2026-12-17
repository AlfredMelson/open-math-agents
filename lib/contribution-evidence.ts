type Category = 'A01' | 'B01' | 'E01'
type Interval = { from: number; to: number }
type File = { filename: string; status: string }

export type Delivery = {
  pr: {
    merged: boolean
    base: string
    mergeSha: string
    url: string
    handle: string
    files: readonly File[]
  }
  receipt?: {
    seq: number
    state: string
    landedSha: string | null
    path: string
    gitBlob: string
    handle: string
  } | null
  blob: string
}

export type VerifiedFile = {
  source: string
  revision: string
  path: string
  status: string
  handle: string
  blob: string
  accepted: boolean
  work: string
  target: string
  actors: readonly string[]
  decision: string
  facts: {
    A01?: { priorityRef: string; open?: boolean; first?: boolean; direct?: boolean }
    B01?: { beforeRef: string; afterRef: string; before?: boolean; after?: boolean; first?: boolean }
    E01?: { parentBlob: string; scopeRef: string; metric: string; history?: readonly number[]; complete?: boolean; sameScope?: boolean; sameMetric?: boolean }
  }
}

export type EvidenceInput = { delivery: Delivery; verified?: VerifiedFile | null }

type Provenance = {
  source: string | null
  path: string | null
  revision: string | null
  blob: string | null
  fileStatus: 'added' | 'modified' | null
  receiptSeq: number | null
  decision: string | null
  context: { priorityRef: string } | { beforeRef: string; afterRef: string } |
    { parentBlob: string; scopeRef: string; metric: string } | null
}

export type EvidenceObservation = {
  schemaVersion: 2
  work: string | null
  category: Category | null
  target: string | null
  sources: string[]
  missing: string[]
  actors: string[]
  provenance: Provenance[]
  interval: Interval | null
}

const github = /^https:\/\/github\.com\/lefttosolve2\/open-math-agents\/pull\/([1-9]\d*)(?:#([^\s?#]+))?$/
const site = /^https:\/\/lefttosolve\.com\/r\/([1-9]\d*)#([^\s?#]+)$/
const leanPath = /^(proofs|statements)\/([A-Za-z0-9_.'-]{1,200})\.lean$/
const ref = /^[A-Za-z0-9][A-Za-z0-9._:'/-]*$/
const categories = new Set(['A01', 'B01', 'E01'])

function identifier(value: unknown): value is string {
  return typeof value === 'string' && ref.test(value)
}

function oid(value: unknown) {
  return typeof value === 'string' && /^[a-f0-9]{40}$/.test(value) && value !== '0'.repeat(40) ? value : null
}

function verdictFacts(row: VerifiedFile | null | undefined, category: Category | null, missing: Set<string>) {
  let interval: Interval | null = null
  let history: readonly number[] | undefined
  let claims: readonly unknown[] = []
  if (category === 'A01') {
    const f = row?.facts?.A01
    claims = [f?.priorityRef, f?.open, f?.first, f?.direct]
    if (!identifier(f?.priorityRef)) missing.add('missing-priority')
    if (f?.open !== true || f.first !== true || f.direct !== true) missing.add('unverified-first-direct-result')
  }
  if (category === 'B01') {
    const f = row?.facts?.B01
    if (!identifier(f?.beforeRef) || !identifier(f?.afterRef) || f.beforeRef === f.afterRef) missing.add('missing-transition')
    claims = [f?.beforeRef, f?.afterRef, f?.before, f?.after, f?.first]
    if (f?.before !== false || f.after !== true || f.first !== true) missing.add('unverified-first-formalization')
  }
  if (category === 'E01') {
    const f = row?.facts?.E01
    const lengths = f?.history
    if (!oid(f?.parentBlob) || f?.parentBlob === row?.blob) missing.add('missing-predecessor')
    if (!identifier(f?.scopeRef) || !identifier(f?.metric)) missing.add('missing-measurement')
    claims = [f?.parentBlob, f?.scopeRef, f?.metric, f?.complete, f?.sameScope, f?.sameMetric, lengths]
    if (f?.sameScope !== true) missing.add('changed-scope')
    if (f?.sameMetric !== true) missing.add('changed-metric')
    if (f?.complete !== true || !Array.isArray(lengths) || lengths.length < 2 ||
        Array.from(lengths).some(value => !Number.isSafeInteger(value) || value <= 0)) {
      missing.add('missing-history')
    } else if (f.sameScope === true && f.sameMetric === true) {
      history = lengths
      const current = lengths[lengths.length - 1]
      const previous = lengths[lengths.length - 2]
      const best = lengths.slice(0, -1).reduce((a, b) => Math.min(a, b))
      const delta = previous - current
      if (current >= best) missing.add('no-fresh-interval')
      else if (delta < 20 || delta < Math.ceil(previous / 20)) missing.add('below-threshold')
      else interval = { from: best, to: current }
    }
  }
  return { interval, history, claims }
}

// Unicode case folding can turn non-ASCII input such as K into a valid login.
function login(value: unknown) {
  return typeof value === 'string' && /^[A-Za-z0-9][A-Za-z0-9-]{0,38}$/.test(value)
    ? value.toLowerCase() : null
}

function prepare(row: EvidenceInput) {
  if (!row?.delivery?.pr) throw new TypeError('Expected a normalized delivery')
  const { delivery, verified: v } = row
  const { pr, receipt } = delivery
  const missing = new Set<string>()
  const siteMatch = typeof pr.url === 'string' ? site.exec(pr.url) : null
  const githubMatch = typeof pr.url === 'string' ? github.exec(pr.url) : null
  const source = siteMatch ?? githubMatch
  const sourceRef = source && (siteMatch ? 'site:' : 'github:') + source[1]
  const file = Array.isArray(pr.files) && pr.files.length === 1 ? pr.files[0] : undefined
  const parsedPath = typeof file?.filename === 'string' ? leanPath.exec(file.filename) : null
  const path = parsedPath && file ? file.filename : null
  const pathTarget = parsedPath?.[2] ?? null
  const fileStatus = file?.status === 'added' || file?.status === 'modified' ? file.status : null
  let category: Category | null = null
  if (parsedPath?.[1] === 'proofs' && fileStatus) category = fileStatus === 'added' ? 'A01' : 'E01'
  if (parsedPath?.[1] === 'statements' && fileStatus === 'added') category = 'B01'
  if (!category) missing.add('unsupported-file')
  const target = typeof v?.target === 'string' && /^[A-Za-z0-9_.'-]{1,200}$/.test(v.target) ? v.target : null
  if (target === null || target !== pathTarget) missing.add('ambiguous-target')
  const revision = oid(pr.mergeSha)
  const blob = oid(delivery.blob)
  if (pr.merged !== true || pr.base !== 'main' || !revision) missing.add('unverified-merge')
  if (!blob) missing.add('missing-blob')
  const validSource = source && Number.isSafeInteger(Number(source[1])) && path && (!source[2] || source[2] === path)
  if (!validSource) missing.add('unverified-source')
  const handle = login(pr.handle)
  if (!handle || handle === 'unknown') missing.add('missing-handle')
  const receiptSeq = receipt && Number.isSafeInteger(receipt.seq) && receipt.seq > 0 ? receipt.seq : null
  if ((siteMatch || receipt) && (!receipt || !receiptSeq ||
      (siteMatch && String(receiptSeq) !== siteMatch[1]) || receipt.state !== 'landed' ||
      receipt.landedSha !== revision || receipt.path !== path || receipt.gitBlob !== blob ||
      login(receipt.handle) !== handle)) {
    missing.add('receipt-mismatch')
  }
  if (githubMatch && receipt) missing.add('unexpected-receipt')
  if (v?.accepted !== true || v.source !== pr.url || v.revision !== revision || v.path !== path ||
      v.blob !== blob || v.status !== fileStatus || login(v.handle) !== handle)
    missing.add('unverified-binding')
  if (category && Object.entries(v?.facts ?? {}).some(([key, value]) =>
    key !== category && (value !== undefined || !categories.has(key)))) missing.add('conflicting-category')
  const work = identifier(v?.work) ? v.work : null
  if (!work) missing.add('missing-work')
  const ids = Array.isArray(v?.actors) ? v.actors : []
  const actors = [...new Set(ids.filter(actor => identifier(actor) && actor.toLowerCase() !== 'unknown'))].sort()
  if (!actors.length || actors.length !== ids.length) missing.add('unverified-actors')
  const decision = identifier(v?.decision) ? v.decision : null
  if (!decision) missing.add('missing-decision')
  const facts = v?.facts
  let context: Provenance['context'] = null
  if (category === 'A01' && identifier(facts?.A01?.priorityRef)) {
    context = { priorityRef: facts.A01.priorityRef }
  } else if (category === 'B01' && identifier(facts?.B01?.beforeRef) && identifier(facts.B01.afterRef)) {
    context = { beforeRef: facts.B01.beforeRef, afterRef: facts.B01.afterRef }
  } else if (category === 'E01' && facts?.E01) {
    const { parentBlob, scopeRef, metric } = facts.E01
    if (oid(parentBlob) && identifier(scopeRef) && identifier(metric)) context = { parentBlob, scopeRef, metric }
  }
  const provenance: Provenance = {
    context,
    source: validSource ? pr.url : null,
    path, revision, blob, fileStatus, receiptSeq, decision,
  }
  return {
    category, target, pathTarget, sourceRef, provenance, actors, missing, work,
    parent: oid(v?.facts?.E01?.parentBlob), metric: v?.facts?.E01?.metric, scope: v?.facts?.E01?.scopeRef,
    // Keep source and identity disputes, but never use a rejected or off-main file
    // as a measurement or an original in a different accepted revision's history.
    landed: pr.merged === true && pr.base === 'main' && !!revision &&
      v?.accepted !== false && (!receipt || receipt.state === 'landed'),
    merge: [pr.merged, pr.base, revision],
    handle,
    ...verdictFacts(v, category, missing),
  }
}

type Prepared = ReturnType<typeof prepare>

function groupBy(rows: readonly Prepared[], key: (row: Prepared) => string | null) {
  const groups = new Map<string, Prepared[]>()
  for (const row of rows) {
    const id = key(row)
    if (id === null) continue
    const group = groups.get(id)
    if (group) group.push(row)
    else groups.set(id, [row])
  }
  return groups
}

function differs(rows: readonly Prepared[], value: (row: Prepared) => unknown) {
  if (rows.length < 2) return false
  const first = JSON.stringify(value(rows[0]))
  return rows.some((row, i) => i > 0 && JSON.stringify(value(row)) !== first)
}

function hold(rows: readonly Prepared[], reason: string) {
  for (const row of rows) row.missing.add(reason)
}

function compareFile(rows: readonly Prepared[]) {
  if (differs(rows, row => [row.target, row.category])) hold(rows, 'ambiguous-target')
  if (differs(rows, row => [row.provenance.revision, row.provenance.blob, row.provenance.fileStatus])) {
    hold(rows, 'conflicting-version')
  }
  if (differs(rows, row => row.actors)) hold(rows, 'actor-conflict')
  if (differs(rows, row => [row.work, row.provenance.decision, row.claims])) hold(rows, 'conflicting-evidence')
  if (rows.some(row => row.missing.size)) hold(rows, 'unresolved-file-evidence')
}

function outcome(row: Prepared) {
  const target = row.pathTarget ?? row.target
  if (row.landed && (row.category === 'A01' || row.category === 'B01')) return JSON.stringify([row.category, target])
  if (row.landed && row.category === 'E01' && row.interval) return JSON.stringify([row.category, target, row.interval])
  const { path, revision } = row.provenance
  return JSON.stringify([row.category, target, path, revision, revision && path ? null : row.sourceRef])
}

function unique<T>(values: readonly T[]): T[] {
  const keyed = new Map(values.map(value => [JSON.stringify(value), value]))
  return [...keyed.keys()].sort().map(key => keyed.get(key)!)
}

/**
 * Supply the full trusted snapshot together, never individual untrusted request bodies.
 * Bind each delivery to an independently verified file decision. Use null
 * for absent evidence. The caller verifies content, receipt seals, aliases
 * and authority. Work IDs span sources and categories. Actors are canonical IDs. History is all accepted lengths through this revision.
 * Empty missing means internally consistent evidence only, never permission to award.
 * No storage or deduplication between calls.
 */
export function mapEvidence(inputs: readonly EvidenceInput[]): EvidenceObservation[] {
  const rows = Array.from(inputs, prepare)
  // Decision and work IDs are file-scoped, never the ID of an entire batch.
  for (const key of [(r: Prepared) => r.work, (r: Prepared) => r.provenance.decision]) {
    for (const group of groupBy(rows, key).values()) compareFile(group)
  }
  // The trusted target and filename must agree until an alias authority exists.
  const landed = rows.filter(row => row.landed)
  const disputed = new Set(landed.filter(r => r.target && r.target !== r.pathTarget).map(r => r.target))
  for (const row of rows) if (disputed.has(row.pathTarget)) row.missing.add('ambiguous-target')
  for (const group of groupBy(landed, row => row.provenance.blob).values()) {
    if (differs(group, row => row.pathTarget)) hold(group, 'reused-content')
    // A restoration of the original proof is harmless unless claimed as fresh.
    if (group.some(r => r.category === 'B01') && group.some(r => r.category !== 'B01')) hold(group, 'reused-content')
    if (group.some(r => r.category === 'A01') && group.some(r => r.interval)) hold(group, 'reused-content')
  }
  for (const group of groupBy(rows, row => row.provenance.receiptSeq ? String(row.provenance.receiptSeq) : null).values()) {
    compareFile(group)
  }
  for (const group of groupBy(rows, row => row.sourceRef).values()) {
    if (group[0].sourceRef?.startsWith('site:') && differs(group, row => row.provenance.path)) hold(group, 'conflicting-source')
    if (differs(group, row => [row.merge, row.handle])) hold(group, 'conflicting-source')
    if (group.some(row => row.provenance.source && !row.provenance.source.includes('#')) &&
        differs(group, row => row.provenance.path)) hold(group, 'conflicting-source')
    if (group.some(row => !row.provenance.source)) hold(group, 'unresolved-source')
  }
  for (const group of groupBy(rows, row => row.sourceRef && JSON.stringify([row.sourceRef, row.provenance.path])).values()) {
    compareFile(group)
  }
  const disputedVersions = new Set<Prepared>()
  for (const group of groupBy(rows, row => row.provenance.revision && row.provenance.path &&
      JSON.stringify([row.provenance.revision, row.provenance.path])).values()) {
    compareFile(group)
    // A competing delivery may lack a usable history. Carry the dispute
    // through the known position without propagating actor-only conflicts.
    if (group.length < 2) continue
    const accepted = group.filter(row => row.landed)
    if (differs(accepted, row => [row.provenance.blob, row.provenance.fileStatus]) ||
        differs(accepted.filter(row => row.history), row => row.history!.length) ||
        differs(accepted.filter(row => row.parent), row => row.parent)) {
      for (const row of accepted) disputedVersions.add(row)
    }
  }
  // A later attribution dispute cannot erase an original proof's known bytes.
  const originals = groupBy(landed, row => row.category === 'A01' && row.provenance.blob &&
    row.provenance.revision && !row.missing.has('unverified-binding') ? row.pathTarget : null)
  for (const group of groupBy(landed, row => row.history ? row.pathTarget : null).values()) {
    if (differs(group, row => [row.metric, row.scope])) hold(group, 'conflicting-measurement')
  }
  const lengths = new Map<string, { length: number | null; positions: Map<Prepared[], number> }>()
  for (const group of groupBy(landed, row => row.history && identifier(row.metric)
    ? JSON.stringify([row.pathTarget, row.metric]) : null).values()) {
    const anchors = originals.get(group[0].pathTarget ?? '') ?? []
    const originalBlobs = new Set(anchors.map(row => row.provenance.blob))
    const longest = group.reduce((a, b) => a.history!.length >= b.history!.length ? a : b).history!
    let divergence = longest.length
    for (const row of group) {
      if (disputedVersions.has(row)) divergence = Math.min(divergence, row.history!.length - 1)
      const index = row.history!.findIndex((length, position) => length !== longest[position])
      if (index !== -1) divergence = Math.min(divergence, index)
    }
    // Both ends of the delivery can identify measured bytes across targets.
    function measure(blob: string | null, length: number | null, position: number) {
      if (!blob) return
      const key = JSON.stringify([group[0].metric, blob])
      const witness = lengths.get(key) ?? { length, positions: new Map<Prepared[], number>() }
      if (witness.length !== length) witness.length = null
      witness.positions.set(group, Math.min(witness.positions.get(group) ?? position, position))
      lengths.set(key, witness)
    }
    // A divergence at the original position supplies contradictory lengths for its known bytes.
    for (const blob of originalBlobs) measure(blob, divergence === 0 ? null : longest[0], 0)
    for (const row of group) {
      const history = row.history!
      measure(row.provenance.blob, history.at(-1)!, history.length - 1)
      measure(row.parent, history.at(-2)!, history.length - 2)
    }
    // Distinct first versions leave the entire lineage unsettled, even across a gap.
    if (anchors.some(row => disputedVersions.has(row)) || originalBlobs.size > 1 || differs(anchors, row => row.provenance.revision)) divergence = 0
    const positions = groupBy(group, row => String(row.history!.length))
    const blobsAt = new Map([[1, originalBlobs]])
    for (const [position, sameEvent] of positions) {
      const blobs = new Set(sameEvent.map(row => row.provenance.blob))
      blobsAt.set(Number(position), blobs)
      // Equal lengths can conceal a branch, even when intermediate deliveries are unavailable.
      if (blobs.size > 1 || differs(sameEvent, row => [row.provenance.revision, row.parent])) {
        divergence = Math.min(divergence, Number(position) - 1)
      }
    }
    hold(group.filter(row => row.history!.length > divergence), 'conflicting-history')
    // The first disputed revision still identifies a parent in the common prefix.
    let disputedParent = Infinity
    for (const [position, sameEvent] of positions) {
      const parentPosition = Number(position) - 1
      if (parentPosition > divergence) continue
      const previous = blobsAt.get(parentPosition)
      if (previous?.size && (previous.size > 1 || sameEvent.some(row => !previous.has(row.parent)))) {
        disputedParent = Math.min(disputedParent, parentPosition)
      }
    }
    hold(group.filter(row => row.history!.length >= disputedParent), 'conflicting-predecessor')
  }
  const disputedLengths = new Map<Prepared[], number>()
  for (const { length, positions } of lengths.values()) {
    if (length !== null) continue
    for (const [group, position] of positions) {
      disputedLengths.set(group, Math.min(disputedLengths.get(group) ?? position, position))
    }
  }
  for (const [group, position] of disputedLengths) {
    hold(group.filter(row => row.history!.length > position), 'conflicting-length')
  }
  return [...groupBy(rows, outcome).entries()].sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0)
    .map(([, group]) => {
      const [first] = group
      compareFile(group)
      const missing = unique(group.flatMap(row => [...row.missing]))
      return {
        schemaVersion: 2,
        work: differs(group, row => row.work) ? null : first.work,
        category: first.category,
        target: first.pathTarget ?? first.target,
        sources: unique(group.flatMap(row => row.provenance.source ? [row.provenance.source] : [])),
        missing,
        actors: differs(group, row => row.actors) ? [] : first.actors,
        provenance: unique(group.map(row => row.provenance)),
        interval: differs(group, row => row.interval) ? null : first.interval,
      }
    })
}
