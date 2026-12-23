import KRFTrace
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Harnack.Rigidity.adapted_add,
    ``AncientKRF.Harnack.Rigidity.rot_add,
    ``AncientKRF.Harnack.Rigidity.common,
    ``AncientKRF.Harnack.Rigidity.GramJet.lower,
    ``AncientKRF.Harnack.Rigidity.traced_K,
    ``AncientKRF.Harnack.Rigidity.traced_reaction,
    ``AncientKRF.Harnack.Rigidity.up_add,
    ``AncientKRF.Harnack.Rigidity.gram_polar,
    ``AncientKRF.Harnack.Rigidity.norm_jet,
    ``AncientKRF.Harnack.Rigidity.gram_jet,
    ``AncientKRF.Harnack.Data.gram_le,
    ``AncientKRF.Harnack.Data.polynomial_id,
    ``AncientKRF.Harnack.Data.correction_id,
    ``AncientKRF.Harnack.Data.correction_le,
    ``AncientKRF.Harnack.Rigidity.GramJet.poly,
    ``AncientKRF.Harnack.Rigidity.GramJet.adjust,
    ``AncientKRF.Harnack.Rigidity.mixed_eq,
    ``AncientKRF.Harnack.Rigidity.polynomial_ge,
    ``AncientKRF.Harnack.Data.trace_majorant,
    ``AncientKRF.Harnack.Data.error_trace,
    ``AncientKRF.Harnack.Rigidity.origin,
    ``AncientKRF.Harnack.Rigidity.zval_eq,
    ``AncientKRF.Harnack.Rigidity.mixed_jet,
    ``AncientKRF.Harnack.Rigidity.nonneg_trace,
    ``AncientKRF.Harnack.Rigidity.constant,
    ``AncientKRF.Harnack.Rigidity.scale,
    ``AncientKRF.Harnack.Rigidity.minus,
    ``AncientKRF.Harnack.Rigidity.total,
    ``AncientKRF.Harnack.Rigidity.polar_jet,
    ``AncientKRF.Harnack.Rigidity.polar_gradient,
    ``AncientKRF.Harnack.Data.sigma_eval,
    ``AncientKRF.Harnack.Data.exact_eval,
    ``AncientKRF.Harnack.Data.cancel_mixed,
    ``AncientKRF.Harnack.Data.cyclic_sum,
    ``AncientKRF.Harnack.Data.traced,
    ``AncientKRF.Harnack.Data.traced_diagonal
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.Harnack.Rigidity.origin
#print axioms AncientKRF.Harnack.Rigidity.GramJet.lower
#print axioms AncientKRF.Harnack.Rigidity.polynomial_ge
#print axioms AncientKRF.Harnack.Rigidity.nonneg_trace
#print axioms AncientKRF.Harnack.Rigidity.mixed_jet
#print axioms AncientKRF.Harnack.Rigidity.gram_jet
#print axioms AncientKRF.Harnack.Data.gram_le
#print axioms AncientKRF.Harnack.Data.traced_diagonal
#print axioms AncientKRF.Harnack.Data.cancel_mixed
