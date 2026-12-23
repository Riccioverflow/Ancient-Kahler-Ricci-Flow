import KRFLocal
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Harnack.Local.continuous_tests,
    ``AncientKRF.Harnack.Local.of_exhaustion,
    ``AncientKRF.Harnack.Local.metric_section,
    ``AncientKRF.Harnack.Local.k_section,
    ``AncientKRF.Harnack.Local.p_section,
    ``AncientKRF.Harnack.Local.m_section,
    ``AncientKRF.Harnack.Local.basis_slot,
    ``AncientKRF.Harnack.Local.basis_near,
    ``AncientKRF.Harnack.Local.slot_two,
    ``AncientKRF.Harnack.Local.slot_three,
    ``AncientKRF.Harnack.Local.slot_four,
    ``AncientKRF.Harnack.Local.along,
    ``AncientKRF.Harnack.Local.along_two,
    ``AncientKRF.Harnack.Local.along_three,
    ``AncientKRF.Harnack.Local.along_four,
    ``AncientKRF.Harnack.Local.Slot.smul,
    ``AncientKRF.Harnack.Local.Slot.rotate,
    ``AncientKRF.Harnack.Local.slot_const,
    ``AncientKRF.Harnack.Local.Slot.eval,
    ``AncientKRF.Harnack.Local.metric,
    ``AncientKRF.Harnack.Local.test,
    ``AncientKRF.Harnack.Local.perturbed_at,
    ``AncientKRF.Harnack.Local.unit_slot,
    ``AncientKRF.Harnack.Local.past
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.Harnack.Local.of_exhaustion
#print axioms AncientKRF.Harnack.Local.continuous_tests
#print axioms AncientKRF.Harnack.Local.basis_near
#print axioms AncientKRF.Harnack.Local.perturbed_at
#print axioms AncientKRF.Harnack.Local.m_section
#print axioms AncientKRF.Harnack.Local.p_section
#print axioms AncientKRF.Harnack.Local.slot_four
#print axioms DifferentialGeometry.RicciFlow.hamiltonMAt_origin_family_continuous
