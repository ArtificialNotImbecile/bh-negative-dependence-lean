import BH
import Lean.Replay
import Lean.Util.CollectAxioms

/-! Run with `lake env lean Audit.lean`. Check the main statements, then
ask Lean to replay this project's constants using only the dependency
environment. Errors in the replay or unapproved axioms fail the command. -/

#print axioms BH.not_conjecture
#print axioms BH.not_conjecture_posdef
#print axioms BH.upper_two
#print axioms BH.sharp_posdef
#print axioms BH.exact_counterexample
#print axioms BH.open_interval
#print axioms BH.five_percent_bound

open Lean in
run_cmd do
  let env ← getEnv
  let localModule := fun (n : Name) => (`BH).isPrefixOf n
  let mut deps : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  let mut theorems := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if !localModule m then continue
    modules := modules + 1
    for imp in md.imports do
      if !localModule imp.module && !deps.any (·.module == imp.module) then
        deps := deps.push imp
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial || ci.isAxiom then
        throwError "unexpected declaration {ci.name}"
      if ci.isTheorem then theorems := theorems + 1
      decls := decls.insert ci.name ci
  unless decls.contains ``BH.not_conjecture && decls.contains ``BH.not_conjecture_posdef do
    throwError "missing target theorem"
  let base ← importModules deps {}
  let checked ← base.replay decls
  let mut visited : CollectAxioms.State := {}
  for (n, _) in decls.toList do
    unless checked.contains n do throwError "replay missed {n}"
    visited := ((CollectAxioms.collect n |>.run checked).run visited).2
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for a in visited.axioms do
    unless allowed.contains a do throwError "unexpected dependency {a}"
  logInfo m!"Kernel replay passed for {decls.size} declarations in {modules} modules ({theorems} theorem declarations)."
  logInfo m!"Transitive axioms {visited.axioms}"
