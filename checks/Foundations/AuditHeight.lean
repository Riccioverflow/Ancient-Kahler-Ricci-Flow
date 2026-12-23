import KRFHeight
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Harnack.Height.curvature,
    ``AncientKRF.Harnack.Height.calabi,
    ``AncientKRF.Harnack.Height.high_support,
    ``AncientKRF.Harnack.Height.low_support,
    ``AncientKRF.Harnack.Height.scaled_cont,
    ``AncientKRF.Harnack.Height.radius_le,
    ``AncientKRF.Harnack.Height.compact,
    ``AncientKRF.Harnack.Height.exhaustion,
    ``AncientKRF.Harnack.Height.finite,
    ``AncientKRF.Harnack.Height.constant,
    ``AncientKRF.Harnack.Height.square,
    ``AncientKRF.Harnack.Height.square_slope,
    ``AncientKRF.Harnack.Height.offset,
    ``AncientKRF.Harnack.Height.quartic,
    ``AncientKRF.Harnack.Height.profile_cont,
    ``AncientKRF.Harnack.Height.one_le,
    ``AncientKRF.Harnack.Height.flat,
    ``AncientKRF.Harnack.Height.high,
    ``AncientKRF.Harnack.Height.dominates,
    ``AncientKRF.Harnack.Height.controls,
    ``AncientKRF.Harnack.Height.small_pow,
    ``AncientKRF.Harnack.Height.cost_nn,
    ``AncientKRF.Harnack.Height.profile_lower,
    ``AncientKRF.Harnack.Height.distanceCost_nn,
    ``AncientKRF.Harnack.Height.distance_bound,
    ``AncientKRF.Harnack.Height.shift_jet,
    ``AncientKRF.Harnack.Height.split_support
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.Harnack.Height.finite
#print axioms AncientKRF.Harnack.Height.exhaustion
#print axioms AncientKRF.Harnack.Height.high_support
#print axioms AncientKRF.Harnack.Height.low_support
#print axioms AncientKRF.Harnack.Height.calabi
#print axioms AncientKRF.Harnack.Height.compact
#print axioms AncientKRF.Harnack.Height.quartic
#print axioms AncientKRF.Harnack.Height.shift_jet
#print axioms DifferentialGeometry.RicciFlow.exists_scaled_distance_calabi_upper_support_of_solution
#print axioms DifferentialGeometry.Geometry.Comparison.continuousOn_riemannianEDistOf
#print axioms DifferentialGeometry.RicciFlow.riemannianEDistOf_antitone_of_ricci_nonnegative
