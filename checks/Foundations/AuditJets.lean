import KRFJets
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Harnack.Jets.Adapted.equation,
    ``AncientKRF.Harnack.Jets.unique,
    ``AncientKRF.Harnack.Jets.d1_eq,
    ``AncientKRF.Harnack.Jets.d2_eq,
    ``AncientKRF.Harnack.Jets.ScalarJet.add,
    ``AncientKRF.Harnack.Jets.ScalarJet.mul,
    ``AncientKRF.Harnack.Jets.ScalarJet.weight,
    ``AncientKRF.Harnack.Jets.Rot.first,
    ``AncientKRF.Harnack.Jets.Rot.second,
    ``AncientKRF.Harnack.Jets.Rot.trace,
    ``AncientKRF.Harnack.Jets.Rot.moving,
    ``AncientKRF.Harnack.Jets.exists_adapted,
    ``AncientKRF.Harnack.Jets.Adapted.turn,
    ``AncientKRF.Harnack.Jets.paired_jets,
    ``AncientKRF.Harnack.Jets.dual_one,
    ``AncientKRF.Harnack.Jets.dual_turn,
    ``AncientKRF.Harnack.Jets.dual_d,
    ``AncientKRF.Harnack.Jets.realize,
    ``AncientKRF.Harnack.Jets.length_eq,
    ``AncientKRF.Harnack.Jets.norm_basis,
    ``AncientKRF.Harnack.Jets.energy_flat,
    ``AncientKRF.Harnack.Jets.Bend.energy_eq,
    ``AncientKRF.Harnack.Jets.dominates,
    ``AncientKRF.Harnack.Jets.excludes,
    ``AncientKRF.Harnack.Jets.gradient_length,
    ``AncientKRF.Harnack.Jets.lap_sum,
    ``AncientKRF.Harnack.Jets.lap_add,
    ``AncientKRF.Harnack.Jets.lap_smul,
    ``AncientKRF.Harnack.Jets.lap_product,
    ``AncientKRF.Harnack.Jets.ScalarJet.minimum,
    ``AncientKRF.Harnack.Jets.moving_skew,
    ``AncientKRF.Harnack.Jets.skew_swap,
    ``AncientKRF.Harnack.Jets.skew_jacobi,
    ``AncientKRF.Harnack.Jets.fixed_speed,
    ``AncientKRF.Harnack.Jets.Moves.norm,
    ``AncientKRF.Harnack.Jets.combined_eq,
    ``AncientKRF.Harnack.Jets.Adapted.scalar,
    ``AncientKRF.Harnack.Jets.combined_jet,
    ``AncientKRF.Harnack.Jets.Adapted.weight,
    ``AncientKRF.Harnack.Jets.pencil_center,
    ``AncientKRF.Harnack.Jets.pencil_rot,
    ``AncientKRF.Harnack.Jets.prescribe,
    ``AncientKRF.Harnack.Jets.normal_form,
    ``AncientKRF.Harnack.Jets.bent_form,
    ``AncientKRF.Harnack.Jets.alt_tensor,
    ``AncientKRF.Harnack.Jets.alt_apply,
    ``AncientKRF.Harnack.Jets.point_quadratic,
    ``AncientKRF.Harnack.Jets.preservation,
    ``AncientKRF.Harnack.Jets.d1_add,
    ``AncientKRF.Harnack.Jets.d1_smul,
    ``AncientKRF.Harnack.Jets.d2_add,
    ``AncientKRF.Harnack.Jets.d2_smul,
    ``AncientKRF.Harnack.Jets.d1_product,
    ``AncientKRF.Harnack.Jets.d2_product,
    ``AncientKRF.Harnack.Jets.up_eval,
    ``AncientKRF.Harnack.Jets.up_unique,
    ``AncientKRF.Harnack.Jets.up_turn,
    ``AncientKRF.Harnack.Jets.value_eq,
    ``AncientKRF.Harnack.Jets.value_test,
    ``AncientKRF.Harnack.Jets.regular_of_smooth,
    ``AncientKRF.Harnack.Jets.Regular.add,
    ``AncientKRF.Harnack.Jets.Regular.mul,
    ``AncientKRF.Harnack.Jets.regular_value,
    ``AncientKRF.Harnack.Jets.regular_length,
    ``AncientKRF.Harnack.Jets.turn_normal,
    ``AncientKRF.Harnack.Jets.on_normal,
    ``AncientKRF.Harnack.Jets.on_normal_one,
    ``AncientKRF.Harnack.Jets.on_normal_two,
    ``AncientKRF.Harnack.Jets.act_one,
    ``AncientKRF.Harnack.Jets.act_two,
    ``AncientKRF.Harnack.Jets.speed_one,
    ``AncientKRF.Harnack.Jets.zero_of_one,
    ``AncientKRF.Harnack.Jets.tup1,
    ``AncientKRF.Harnack.Jets.tup2,
    ``AncientKRF.Harnack.Jets.tup3,
    ``AncientKRF.Harnack.Jets.prod_apply,
    ``AncientKRF.Harnack.Jets.dprod_apply,
    ``AncientKRF.Harnack.Jets.skew_eval,
    ``AncientKRF.Harnack.Jets.skew_d,
    ``AncientKRF.Harnack.Jets.skew_lap
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.Harnack.Jets.preservation
#print axioms AncientKRF.Harnack.Jets.excludes
#print axioms AncientKRF.Harnack.Jets.combined_jet
#print axioms AncientKRF.Harnack.Jets.Adapted.equation
#print axioms AncientKRF.Harnack.Jets.Adapted.weight
#print axioms AncientKRF.Harnack.Jets.Moves.norm
#print axioms AncientKRF.Harnack.Jets.paired_jets
#print axioms AncientKRF.Harnack.Jets.Rot.trace
#print axioms AncientKRF.Harnack.Jets.moving_skew
#print axioms AncientKRF.Harnack.Jets.value_test
#print axioms AncientKRF.Harnack.Jets.ScalarJet.minimum
#print axioms DifferentialGeometry.RicciFlow.hamilton_harnack_block_exact_evolution_of_tensor_test_jet
