import KRFSelection
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.PeakFlow.train,
    ``AncientKRF.PeakFlow.second,
    ``AncientKRF.Infinity.slow_select,
    ``AncientKRF.Infinity.train,
    ``AncientKRF.Infinity.slow_point
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.Infinity.slow_point
#print axioms AncientKRF.Infinity.slow_select
#print axioms AncientKRF.PeakFlow.second
