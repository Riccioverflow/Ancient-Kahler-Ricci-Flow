import KRFMeasure
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Backward.flat_or_prescribed,
    ``AncientKRF.Backward.capture_levels,
    ``AncientKRF.Backward.infimum_limit
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.Backward.flat_or_prescribed
#print axioms AncientKRF.Backward.infimum_limit
#print axioms AncientKRF.Backward.capture_levels
