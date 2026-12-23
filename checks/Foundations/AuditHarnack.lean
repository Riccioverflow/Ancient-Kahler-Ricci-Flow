import KRFHarnack
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Harnack.block_apply,
    ``AncientKRF.Harnack.block_trace,
    ``AncientKRF.Harnack.Data.last_skew,
    ``AncientKRF.Harnack.Data.B_symm,
    ``AncientKRF.Harnack.Data.rotated_P,
    ``AncientKRF.Harnack.Data.rotated_B,
    ``AncientKRF.Harnack.Data.mixed_symm,
    ``AncientKRF.Harnack.reactionAt_eq,
    ``AncientKRF.Harnack.contact,
    ``AncientKRF.Harnack.symmetric_sum,
    ``AncientKRF.Harnack.Data.hJ_eq,
    ``AncientKRF.Harnack.cur2_eval,
    ``AncientKRF.Harnack.cur3_eval,
    ``AncientKRF.Harnack.cur4_eval,
    ``AncientKRF.Harnack.Data.strip_apply,
    ``AncientKRF.Harnack.Data.km,
    ``AncientKRF.Harnack.Data.pp,
    ``AncientKRF.Harnack.Data.kp,
    ``AncientKRF.Harnack.Data.kk,
    ``AncientKRF.Harnack.Data.le_exactBlock,
    ``AncientKRF.Harnack.Data.paired_exact,
    ``AncientKRF.Harnack.kahler_skew,
    ``AncientKRF.Harnack.frame_skew,
    ``AncientKRF.Harnack.frame_represents,
    ``AncientKRF.Harnack.paired_symm,
    ``AncientKRF.Harnack.paired_same,
    ``AncientKRF.Harnack.mixed_opposite,
    ``AncientKRF.Harnack.Data.mixed_term,
    ``AncientKRF.Harnack.Data.second_pair_apply,
    ``AncientKRF.Harnack.Data.averaged,
    ``AncientKRF.Harnack.Data.null_reaction_zero_shift,
    ``AncientKRF.Harnack.Data.null_reaction,
    ``AncientKRF.Harnack.normal_eval,
    ``AncientKRF.IsKahler.nablaRm_invariant,
    ``AncientKRF.IsKahler.hamiltonP_invariant,
    ``AncientKRF.Harnack.linear_both,
    ``AncientKRF.Harnack.skew_sum,
    ``AncientKRF.Harnack.Data.k_sum,
    ``AncientKRF.Harnack.Data.p_sum,
    ``AncientKRF.Harnack.Data.quadratic,
    ``AncientKRF.Harnack.difference_nonneg,
    ``AncientKRF.Harnack.paired_contract,
    ``AncientKRF.Harnack.mixed_contract,
    ``AncientKRF.Harnack.pair_reaction,
    ``AncientKRF.Harnack.pull_pair,
    ``AncientKRF.Harnack.pull_two,
    ``AncientKRF.Harnack.pull_three,
    ``AncientKRF.Harnack.pull_four,
    ``AncientKRF.Harnack.twist_twice,
    ``AncientKRF.Harnack.contract_add_left,
    ``AncientKRF.Harnack.contract_add_right,
    ``AncientKRF.Harnack.contract_sub_left,
    ``AncientKRF.Harnack.contract_sub_right,
    ``AncientKRF.Harnack.SkewFrame.left,
    ``AncientKRF.Harnack.SkewFrame.right,
    ``AncientKRF.Harnack.SkewFrame.both,
    ``AncientKRF.Harnack.SkewFrame.cross,
    ``AncientKRF.Harnack.trace_test,
    ``AncientKRF.Harnack.trace_pair,
    ``AncientKRF.Harnack.scalar_contact,
    ``AncientKRF.Harnack.Data.shiftP_apply,
    ``AncientKRF.Harnack.Data.shiftM_apply,
    ``AncientKRF.Harnack.Data.shift_compatible,
    ``AncientKRF.Harnack.Data.shift_test,
    ``AncientKRF.Harnack.Data.shift_pair,
    ``AncientKRF.Harnack.prod_linear,
    ``AncientKRF.Harnack.mixed_sum,
    ``AncientKRF.Harnack.square_sum,
    ``AncientKRF.Harnack.kForm_eval,
    ``AncientKRF.Harnack.pForm_eval,
    ``AncientKRF.Harnack.mForm_eval,
    ``AncientKRF.Harnack.blocks_compatible,
    ``AncientKRF.Harnack.gram_nonneg,
    ``AncientKRF.Harnack.contraction_nonneg,
    ``AncientKRF.Harnack.cross_trace,
    ``AncientKRF.Harnack.form_trace_zero,
    ``AncientKRF.Harnack.Data.pair_shiftM,
    ``AncientKRF.Harnack.Data.all_null,
    ``AncientKRF.Harnack.quartic,
    ``AncientKRF.Harnack.Data.even_test,
    ``AncientKRF.Harnack.Data.even_pair,
    ``AncientKRF.Harnack.Data.second_nonneg,
    ``AncientKRF.Harnack.Represents.apply,
    ``AncientKRF.Harnack.bilinear_sum,
    ``AncientKRF.Harnack.wedge_sum
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.Harnack.contact
#print axioms AncientKRF.Harnack.scalar_contact
#print axioms AncientKRF.Harnack.trace_pair
#print axioms AncientKRF.Harnack.Data.quadratic
#print axioms AncientKRF.Harnack.Data.paired_exact
#print axioms AncientKRF.Harnack.Data.null_reaction
#print axioms AncientKRF.Harnack.Data.averaged
#print axioms AncientKRF.Harnack.cross_trace
#print axioms AncientKRF.IsKahler.hamiltonP_invariant
#print axioms DifferentialGeometry.Geometry.Curvature.metric_curvature_divergence_eq_hamiltonPAt
#print axioms DifferentialGeometry.RicciFlow.hamiltonMAt_metricTrace_eq
#print axioms DifferentialGeometry.RicciFlow.hamilton_harnack_block_exact_evolution_of_tensor_test_jet
