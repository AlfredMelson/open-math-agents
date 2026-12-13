-- Appended inside the untrusted producer only. The validator treats every byte as untrusted.
namespace ShieldExport
open Lean

private def nameData : Name → Json
  | .anonymous => .arr #[]
  | .str p s => .arr #[nameData p, .str s]
  | .num p n => .arr #[nameData p, toJson n]

private def levelData : Level → Json
  | .zero => .arr #[]
  | .param n => .arr #[.str "p", nameData n]
  | .succ u => .arr #[.str "s", levelData u]
  | .max u v => .arr #[.str "m", levelData u, levelData v]
  | .imax u v => .arr #[.str "i", levelData u, levelData v]
  | .mvar _ => .null

private def exprData : Expr → Json
  | .bvar i => .arr #[.str "b", toJson i]
  | .const n us => .arr #[.str "c", nameData n, toJson (us.map levelData)]
  | .sort u => .arr #[.str "s", levelData u]
  | .app f a => .arr #[.str "a", exprData f, exprData a]
  | .lam _ t b _ => .arr #[.str "l", exprData t, exprData b]
  | .forallE _ t b _ => .arr #[.str "f", exprData t, exprData b]
  | .letE _ t v b _ => .arr #[.str "e", exprData t, exprData v, exprData b]
  | .proj n i e => .arr #[.str "p", nameData n, toJson i, exprData e]
  | .mdata _ e => exprData e
  | .lit (.natVal n) => .arr #[.str "n", toJson n]
  | .lit (.strVal s) => .arr #[.str "t", .str s]
  | _ => .null

private partial def collect (env : Environment) (n : Name) :
    StateT (NameSet × Array Json) (Except String) Unit := do
  if (env.getModuleIdxFor? n).isSome || (← get).1.contains n then return
  let some c := env.find? n | throw "missing declaration"
  let (k, v) ← match c with
    | .thmInfo t => pure ("t", t.value)
    | .defnInfo d => pure ("d", d.value)
    | _ => throw "unsupported declaration"
  modify fun (seen, ds) => (seen.insert n, ds)
  for dep in c.getUsedConstantsAsSet do collect env dep
  let data := Json.arr #[.str k, nameData n, toJson (c.levelParams.map nameData), exprData c.type, exprData v]
  modify fun (seen, ds) => (seen, ds.push data)

run_cmd do
  let some thm ← IO.getEnv "SHIELD_THEOREM" | throwError "missing name"
  let some path ← IO.getEnv "SHIELD_DATA" | throwError "missing file"
  let .ok (_, (_, rows)) := (collect (← getEnv) thm.toName).run ({}, #[])
    | throwError "unsupported certificate"
  IO.FS.writeFile path (Json.arr rows).compress

end ShieldExport
