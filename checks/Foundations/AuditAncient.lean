import KRFAncient
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.AncientFlow.KappaSolution.peak_harnack,
    ``AncientKRF.Harnack.Ancient.at_peak,
    ``AncientKRF.Harnack.Ancient.sharp,
    ``AncientKRF.Harnack.Ancient.trace_shift,
    ``AncientKRF.Harnack.Ancient.trace_eq,
    ``AncientKRF.Harnack.Ancient.paired_nonneg,
    ``AncientKRF.Harnack.Ancient.equality,
    ``AncientKRF.Harnack.Ancient.mbar_eval,
    ``AncientKRF.Harnack.Ancient.compatible,
    ``AncientKRF.Harnack.Ancient.shifted_test,
    ``AncientKRF.Harnack.Ancient.shifted_pair
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.AncientFlow.KappaSolution.peak_harnack
#print axioms AncientKRF.Harnack.Ancient.sharp
#print axioms AncientKRF.Harnack.Ancient.at_peak
#print axioms AncientKRF.Harnack.Ancient.equality
#print axioms AncientKRF.Harnack.Ancient.paired_nonneg
#print axioms AncientKRF.Harnack.Ancient.trace_eq
#print axioms AncientKRF.Harnack.Ancient.shifted_pair
