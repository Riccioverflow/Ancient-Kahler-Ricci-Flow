import KRFTailLimit
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.AtInfinity.tensor_limit,
    ``AncientKRF.AtInfinity.invariant,
    ``AncientKRF.AtInfinity.identities,
    ``AncientKRF.AtInfinity.bk,
    ``AncientKRF.AtInfinity.rm_converges,
    ``AncientKRF.AtInfinity.scalar_converges,
    ``AncientKRF.AtInfinity.pinching,
    ``AncientKRF.AtInfinity.bounded,
    ``AncientKRF.AtInfinity.nonflat,
    ``AncientKRF.AtInfinity.ricci,
    ``AncientKRF.AtInfinity.metric_antitone,
    ``AncientKRF.AtInfinity.distance_antitone,
    ``AncientKRF.AtInfinity.increasing,
    ``AncientKRF.AtInfinity.centered,
    ``AncientKRF.AtInfinity.smooth_tail,
    ``AncientKRF.AtInfinity.smooth_on_compacts,
    ``AncientKRF.AtInfinity.positive,
    ``AncientKRF.AtInfinity.covers,
    ``AncientKRF.AtInfinity.step,
    ``AncientKRF.AtInfinity.diag_mono,
    ``AncientKRF.AtInfinity.nested,
    ``AncientKRF.AtInfinity.factor,
    ``AncientKRF.AtInfinity.diag_converges,
    ``AncientKRF.AtInfinity.agree,
    ``AncientKRF.AtInfinity.metric_eq,
    ``AncientKRF.AtInfinity.eternal_kappa,
    ``AncientKRF.AtInfinity.peak,
    ``AncientKRF.AtInfinity.eventually_bijective,
    ``AncientKRF.AtInfinity.intertwines,
    ``AncientKRF.AtInfinity.good_times,
    ``AncientKRF.AtInfinity.form_limit,
    ``AncientKRF.AtInfinity.pulled_orthogonal,
    ``AncientKRF.AtInfinity.fiber_exists,
    ``AncientKRF.AtInfinity.complex_limit,
    ``AncientKRF.AtInfinity.square,
    ``AncientKRF.AtInfinity.orthogonal,
    ``AncientKRF.AtInfinity.solves_window,
    ``AncientKRF.AtInfinity.solves,
    ``AncientKRF.AtInfinity.initial,
    ``AncientKRF.AtInfinity.complete,
    ``AncientKRF.AtInfinity.noncollapsed,
    ``AncientKRF.AtInfinity.normalized,
    ``AncientKRF.AtInfinity.scalar_bounds,
    ``AncientKRF.AtInfinity.pull_converges,
    ``AncientKRF.AtInfinity.pulled_parallel,
    ``AncientKRF.AtInfinity.complex_parallel,
    ``AncientKRF.AtInfinity.kahler,
    ``AncientKRF.AtInfinity.simultaneous,
    ``AncientKRF.AtInfinity.joint_smooth,
    ``AncientKRF.AtInfinity.evolution,
    ``AncientKRF.AtInfinity.critical,
    ``AncientKRF.AtInfinity.diagonal_models,
    ``AncientKRF.AtInfinity.local_pullbacks,
    ``AncientKRF.AtInfinity.seed_exists,
    ``AncientKRF.AtInfinity.extract
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.AtInfinity.seed_exists
#print axioms AncientKRF.AtInfinity.extract
#print axioms AncientKRF.AtInfinity.smooth_tail
#print axioms AncientKRF.AtInfinity.smooth_on_compacts
#print axioms AncientKRF.AtInfinity.eternal_kappa
#print axioms AncientKRF.AtInfinity.peak
