import KRFBackward
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Backward.tensor_limit,
    ``AncientKRF.Backward.invariant,
    ``AncientKRF.Backward.identities,
    ``AncientKRF.Backward.bk,
    ``AncientKRF.Backward.rm_converges,
    ``AncientKRF.Backward.scalar_converges,
    ``AncientKRF.Backward.pinching,
    ``AncientKRF.Backward.bounded,
    ``AncientKRF.Backward.at_mark,
    ``AncientKRF.Backward.increasing,
    ``AncientKRF.Backward.centered,
    ``AncientKRF.Backward.smooth_tail,
    ``AncientKRF.Backward.smooth_on_compacts,
    ``AncientKRF.Backward.positive,
    ``AncientKRF.Backward.covers,
    ``AncientKRF.Backward.step,
    ``AncientKRF.Backward.diag_mono,
    ``AncientKRF.Backward.nested,
    ``AncientKRF.Backward.factor,
    ``AncientKRF.Backward.diag_converges,
    ``AncientKRF.Backward.agree,
    ``AncientKRF.Backward.metric_eq,
    ``AncientKRF.Backward.eventually_bijective,
    ``AncientKRF.Backward.intertwines,
    ``AncientKRF.Backward.good_times,
    ``AncientKRF.Backward.form_limit,
    ``AncientKRF.Backward.pulled_orthogonal,
    ``AncientKRF.Backward.fiber_exists,
    ``AncientKRF.Backward.complex_limit,
    ``AncientKRF.Backward.square,
    ``AncientKRF.Backward.orthogonal,
    ``AncientKRF.Backward.time_shift,
    ``AncientKRF.Backward.smooth,
    ``AncientKRF.Backward.equation,
    ``AncientKRF.Backward.solves_original,
    ``AncientKRF.Backward.curvature,
    ``AncientKRF.Backward.marked,
    ``AncientKRF.Backward.full,
    ``AncientKRF.Backward.blowdown,
    ``AncientKRF.Backward.solves_window,
    ``AncientKRF.Backward.solves,
    ``AncientKRF.Backward.initial,
    ``AncientKRF.Backward.complete,
    ``AncientKRF.Backward.noncollapsed,
    ``AncientKRF.Backward.scalar_bounds,
    ``AncientKRF.Backward.pull_converges,
    ``AncientKRF.Backward.pulled_parallel,
    ``AncientKRF.Backward.complex_parallel,
    ``AncientKRF.Backward.kahler,
    ``AncientKRF.Backward.simultaneous,
    ``AncientKRF.Backward.joint_smooth,
    ``AncientKRF.Backward.evolution,
    ``AncientKRF.Backward.diagonal_models,
    ``AncientKRF.Backward.local_pullbacks,
    ``AncientKRF.Backward.seed_exists,
    ``AncientKRF.Backward.extract
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.Backward.blowdown
#print axioms AncientKRF.Backward.full
#print axioms AncientKRF.Backward.marked
#print axioms AncientKRF.Backward.simultaneous
#print axioms AncientKRF.Backward.curvature
#print axioms AncientKRF.Backward.smooth_on_compacts
#print axioms AncientKRF.Backward.smooth_tail
#print axioms AncientKRF.Backward.noncollapsed
#print axioms AncientKRF.Backward.solves_original
