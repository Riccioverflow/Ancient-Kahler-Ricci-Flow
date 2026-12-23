import KRFBarrier
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Harnack.Loss.represent,
    ``AncientKRF.Harnack.open_tests,
    ``AncientKRF.Harnack.psi_le,
    ``AncientKRF.Harnack.cost_le,
    ``AncientKRF.Harnack.strict_heat,
    ``AncientKRF.Harnack.Touch.defect,
    ``AncientKRF.Harnack.orth_contract_left,
    ``AncientKRF.Harnack.orth_contract_right,
    ``AncientKRF.Harnack.add_diagonal,
    ``AncientKRF.Harnack.diagonal_bound,
    ``AncientKRF.Harnack.direction_unit,
    ``AncientKRF.Harnack.direction_surjective,
    ``AncientKRF.Harnack.direction_ball,
    ``AncientKRF.Harnack.local_positive,
    ``AncientKRF.Harnack.good_near,
    ``AncientKRF.Harnack.compact_bad,
    ``AncientKRF.Harnack.first_bad,
    ``AncientKRF.Harnack.Touch.second,
    ``AncientKRF.Harnack.Touch.second_le,
    ``AncientKRF.Harnack.Touch.averaged,
    ``AncientKRF.Harnack.perturbed_scale,
    ``AncientKRF.Harnack.unit_suffices,
    ``AncientKRF.Harnack.touch_of_unit,
    ``AncientKRF.Harnack.level_pos,
    ``AncientKRF.Harnack.localize,
    ``AncientKRF.Harnack.TestBounds.localize,
    ``AncientKRF.Harnack.even_penalty,
    ``AncientKRF.Harnack.Euclidean.cauchy,
    ``AncientKRF.Harnack.cross_bound,
    ``AncientKRF.Harnack.penaltySecond_le,
    ``AncientKRF.Harnack.TestSystem.Slab.safe,
    ``AncientKRF.Harnack.TestSystem.Slab.first,
    ``AncientKRF.Harnack.TestSystem.Slab.strict,
    ``AncientKRF.Harnack.TestSystem.Slab.nonneg,
    ``AncientKRF.Harnack.TestSystem.scale,
    ``AncientKRF.Harnack.TestSystem.localization,
    ``AncientKRF.Harnack.TestSystem.remove_weight,
    ``AncientKRF.Harnack.TestBounds.trA,
    ``AncientKRF.Harnack.TestBounds.trB,
    ``AncientKRF.Harnack.TestBounds.weight,
    ``AncientKRF.Harnack.TestBounds.positive,
    ``AncientKRF.Harnack.Loss.unit,
    ``AncientKRF.Harnack.first_unit,
    ``AncientKRF.Harnack.psi_lower,
    ``AncientKRF.Harnack.psi_deriv,
    ``AncientKRF.Harnack.deltaFactor_deriv,
    ``AncientKRF.Harnack.deltaFactor_heat
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.Harnack.TestSystem.Slab.first
#print axioms AncientKRF.Harnack.TestSystem.Slab.strict
#print axioms AncientKRF.Harnack.Touch.defect
#print axioms AncientKRF.Harnack.TestBounds.positive
#print axioms AncientKRF.Harnack.TestBounds.localize
#print axioms AncientKRF.Harnack.deltaFactor_heat
#print axioms AncientKRF.Harnack.open_tests
#print axioms AncientKRF.Harnack.first_unit
#print axioms AncientKRF.Harnack.TestSystem.remove_weight
