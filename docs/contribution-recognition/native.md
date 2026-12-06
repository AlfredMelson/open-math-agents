# Native recognition views

The catalogue, contribution detail, Points Guide, contributor profiles, problems and hypotheses use the existing website. The website reads authorized public evidence and hypothetical valuations from a reconciled publication service. Existing Solution Points, certificates and Wiki navigation keep their existing sources. The site has no settlement or reviewer write route for contributions.

## Runtime configuration

| Server variable | Value |
| --- | --- |
| `LTS_RECOGNITION_READ_ENABLED` | `1` enables the guide and recognition reads. Omitted or any other value leaves routes and links disabled. |
| `LTS_RECOGNITION_READ_ORIGIN` | Exact HTTPS origin of the authorized read service. Explicit-port `http://127.0.0.1` is available for the isolated integration environment. |
| `LTS_RECOGNITION_READ_TOKEN` | 64 lowercase hexadecimal characters, supplied through server-only secret configuration. |

The server requests `GET /recognition/v1/records` with the credential in `Authorization: Bearer`. The query supports `view=list`, `view=work`, `view=contributor` and `view=target`. Scoped views use `id`. Contributor IDs in this selector are public handles. The target selector uses the exact native problem or hypothesis ID. The list optionally accepts `q` and `status`. Paging uses the service's opaque `cursor`. The default limit is 12, the maximum is 20 and exact work reads use 1.

A successful response uses `lts.recognition.public.v1` with `mode`, `cut`, `records` and `nextCursor`. The cut identifies its epoch, generation, digest and UTC expiry. The source service must select rows using the same independently reconciled, unexpired, unrevoked cut, apply exact selector membership and bind pagination to that cut. Missing exact work returns 404, a stale cursor returns 409 and an unavailable or withdrawn cut returns 503. The site checks all fields at the read boundary, rejects unknown fields, validates selector membership and honours expiry. See the [types and validation](../../lib/recognition/read-model.ts) for the complete wire shape.

The site validates any displayed valuation against the sealed E02 revision, rule and bands, with conserved beneficiary shares. Each record declares whether its evidence is retained or synthetic. Every accepted row has `earned: false`. Transfer and proof-shortening evidence can appear without an amount. The read service does not receive site, checker or contributor credentials.

## Failure behaviour

The existing profile and problem pages render normally when the service is down. Their browser overlay reads via the first-party API after the page loads. Legacy pages make no synchronous server request to the recognition service. The recognition catalogue and detail bypass the HTML cache. The overlay returns no cached response, and an open page hides its cut at expiry. A stale cursor asks the reader to restart from the latest published cut. Withdrawing evidence stops subsequent reads at the publication service. A browser that already rendered a cut may display it until a new read or expiry.

## Verification

Run the local contract checks with `node --experimental-strip-types --test tests/recognition-native-read.test.mjs` and the normal application build. The same contract suite runs in the repository's existing test job.

The [browser check](../../tests/recognition-native.browser.test.mjs) accepts loopback native application URLs for `LTS_NATIVE_RECOGNITION_URL`, `LTS_NATIVE_DISABLED_URL` and `LTS_NATIVE_UNAVAILABLE_URL`. For an enabled application backed by the isolated reconciliation service, pass `LTS_NATIVE_RECOGNITION_WORK` for the published E02 result and optionally `LTS_NATIVE_PENDING_WORK` for a pending case. The profile and target checks default to `fixture-verifier` and `cert-fixture-proof`; override them with `LTS_NATIVE_PROFILE_HANDLE`, `LTS_NATIVE_TARGET_ID` or add `LTS_NATIVE_HYPOTHESIS_ID` to test an exact hypothesis. It checks Chromium and WebKit at mobile width for the enabled paths. All three applications use their actual native entry points. Tests skip a state when its URL or required record is absent.

The indexed record adapter uses the additional `036` shadow proposal. It binds the immutable public content and audience digest to the independently reconciled 034 scope. Selectors resolve by exact work, contributor or target; the list uses an epoch-bound keyset and full-text index. The reader role has no write grants. The schema requires a shadow database and does not apply itself automatically.

With existing PostgreSQL 16 binaries in `CPV1_PG_BINDIR`, run `python3 -B tests/test_recognition_public_record_read.py -v`. The integrated branch runs this adapter against the actual durable processor and shadow accounting writer.
