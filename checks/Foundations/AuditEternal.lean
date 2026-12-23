import KRFEternal
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Eternal.smul_two,
    ``AncientKRF.Eternal.algebraic,
    ``AncientKRF.Eternal.tensor_limit,
    ``AncientKRF.Eternal.invariant,
    ``AncientKRF.Eternal.identities,
    ``AncientKRF.Eternal.bk,
    ``DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.marked_of_canonical,
    ``AncientKRF.Eternal.rm_converges,
    ``AncientKRF.Eternal.scalar_converges,
    ``AncientKRF.Eternal.pinching,
    ``AncientKRF.Eternal.bounded,
    ``AncientKRF.Eternal.nonflat,
    ``AncientKRF.Eternal.ricci,
    ``AncientKRF.Eternal.metric_antitone,
    ``AncientKRF.Eternal.distance_antitone,
    ``DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.control,
    ``AncientKRF.Eternal.increasing,
    ``AncientKRF.Eternal.centered,
    ``AncientKRF.Eternal.smooth_tail,
    ``AncientKRF.Eternal.smooth_on_compacts,
    ``AncientKRF.Eternal.positive,
    ``AncientKRF.Eternal.covers,
    ``AncientKRF.Eternal.step,
    ``AncientKRF.Eternal.diag_mono,
    ``AncientKRF.Eternal.nested,
    ``AncientKRF.Eternal.factor,
    ``AncientKRF.Eternal.diag_converges,
    ``AncientKRF.Eternal.agree,
    ``AncientKRF.Eternal.metric_eq,
    ``AncientKRF.Eternal.eventually_bijective,
    ``AncientKRF.Eternal.intertwines,
    ``AncientKRF.Eternal.good_times,
    ``AncientKRF.Eternal.form_limit,
    ``AncientKRF.Eternal.pulled_orthogonal,
    ``AncientKRF.Eternal.fiber_exists,
    ``AncientKRF.Eternal.complex_limit,
    ``AncientKRF.Eternal.square,
    ``AncientKRF.Eternal.orthogonal,
    ``AncientKRF.Eternal.solves_window,
    ``AncientKRF.Eternal.solves,
    ``AncientKRF.Eternal.initial,
    ``AncientKRF.Eternal.complete,
    ``AncientKRF.Eternal.noncollapsed,
    ``AncientKRF.Eternal.normalized,
    ``AncientKRF.Eternal.scalar_bounds,
    ``AncientKRF.Eternal.pull_converges,
    ``AncientKRF.Eternal.critical,
    ``AncientKRF.Eternal.real_limit,
    ``AncientKRF.Eternal.algebraic_limit,
    ``AncientKRF.AncientFlow.KappaSolution.eternal_limit,
    ``AncientKRF.LinearLimit.moving,
    ``AncientKRF.LinearLimit.moving_form,
    ``AncientKRF.LinearLimit.cofinal,
    ``AncientKRF.LinearLimit.compact_limit,
    ``AncientKRF.LinearLimit.vector_limit,
    ``AncientKRF.LinearLimit.endomorphism_limit,
    ``AncientKRF.LocalEquation.joint,
    ``AncientKRF.LocalEquation.equation,
    ``AncientKRF.LocalEquation.smooth,
    ``AncientKRF.LocalEquation.smooth_limit,
    ``DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.marked_of_open_bounds,
    ``DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.riemann_converges,
    ``DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.tensor_converges,
    ``DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.canonicalSeed,
    ``AncientKRF.Eternal.seed_exists,
    ``AncientKRF.Eternal.extract,
    ``AncientKRF.tensor_local_pullback,
    ``AncientKRF.Volume.buffered,
    ``AncientKRF.Volume.pass
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.AncientFlow.KappaSolution.eternal_limit
