-- Trusted replay. Never load a candidate module, .olean, plugin, option, tactic, or source here.
-- Only this fixed decoder may turn the producer's data into kernel declarations.
namespace ShieldReplay
open Lean

private partial def nameData (j : Json) : Except String Name := do
  match ← j.getArr? with
  | #[] => return .anonymous
  | #[p, .str s] => return .str (← nameData p) s
  | #[p, n] => return .num (← nameData p) (← n.getNat?)
  | _ => throw "name"

private partial def levelData (j : Json) : Except String Level := do
  match ← j.getArr? with
  | #[] => return .zero
  | #[.str "p", n] => return .param (← nameData n)
  | #[.str "s", u] => return mkLevelSucc (← levelData u)
  | #[.str "m", u, v] => return mkLevelMax (← levelData u) (← levelData v)
  | #[.str "i", u, v] => return mkLevelIMax (← levelData u) (← levelData v)
  | _ => throw "level"

private partial def exprData (j : Json) : Except String Expr := do
  match ← j.getArr? with
  | #[.str "b", i] => return mkBVar (← i.getNat?)
  | #[.str "c", n, us] => return mkConst (← nameData n) (← (← us.getArr?).toList.mapM levelData)
  | #[.str "s", u] => return mkSort (← levelData u)
  | #[.str "a", f, a] => return mkApp (← exprData f) (← exprData a)
  | #[.str "l", t, b] => return mkLambda .anonymous .default (← exprData t) (← exprData b)
  | #[.str "f", t, b] => return mkForall .anonymous .default (← exprData t) (← exprData b)
  | #[.str "e", t, v, b] => return mkLet .anonymous (← exprData t) (← exprData v) (← exprData b)
  | #[.str "p", n, i, e] => return mkProj (← nameData n) (← i.getNat?) (← exprData e)
  | #[.str "n", n] => return mkRawNatLit (← n.getNat?)
  | #[.str "t", .str s] => return mkStrLit s
  | _ => throw "expression"

private def decode (row : Json) : Except String Declaration := do
  let #[k, n, ps, t, v] ← row.getArr? | throw "declaration"
  let name ← nameData n
  let levelParams ← (← ps.getArr?).toList.mapM nameData
  let type ← exprData t
  let value ← exprData v
  match k with
  | .str "t" => return .thmDecl { name, levelParams, type, value }
  | .str "d" => return .defnDecl { name, levelParams, type, value, hints := .opaque, safety := .safe }
  | _ => throw "unsupported declaration"

run_cmd do
  let some path ← IO.getEnv "SHIELD_DATA" | throwError "missing file"
  let some thm ← IO.getEnv "SHIELD_THEOREM" | throwError "missing name"
  let some forbidden ← IO.getEnv "SHIELD_FORBIDDEN" | throwError "missing target"
  let some hypotheses ← IO.getEnv "SHIELD_HYPOTHESES" | throwError "missing hypotheses"
  let original ← getEnv
  let .ok rows := (Json.parse (← IO.FS.readFile path)).bind Json.getArr? | throwError "certificate"
  if rows.isEmpty || rows.size > 4096 || (← getEnv).contains thm.toName then throwError "declarations"
  for row in rows do
    let .ok decl := decode row | throwError "invalid declaration"
    -- A catalogue theorem's type is the target. Its proof is never evidence.
    let .some (type, value) := (match decl with
      | .thmDecl d => some (d.type, d.value)
      | .defnDecl d => some (d.type, d.value)
      | _ => none) | throwError "unsupported declaration"
    if !forbidden.isEmpty && (type.getUsedConstantsAsSet.contains forbidden.toName ||
        value.getUsedConstantsAsSet.contains forbidden.toName) then throwError "upstream proof"
    -- Check synchronously even when asynchronous elaboration is enabled.
    let .ok _ := Kernel.Environment.addDecl (← getEnv).toKernelEnv {} decl
      | throwError "kernel rejected declaration"
    Lean.Elab.Command.liftCoreM <| Lean.addDecl decl
  for h in hypotheses.splitOn " " do
    unless h.isEmpty do
      if original.contains h.toName then throwError "imported hypothesis"
      let some (.defnInfo d) := (← getEnv).find? h.toName | throwError "missing hypothesis"
      unless d.type == mkSort .zero do throwError "hypothesis type"
  let axioms ← Lean.collectAxioms thm.toName
  unless axioms.all (fun n => [``propext, ``Classical.choice, ``Quot.sound].contains n) do
    throwError "forbidden axiom"

end ShieldReplay
