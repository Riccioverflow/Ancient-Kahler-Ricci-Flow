import KRFControl
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Harnack.bound_two,
    ``AncientKRF.Harnack.bound_three,
    ``AncientKRF.Harnack.bound_four,
    ``AncientKRF.Harnack.ricci_bound_unit,
    ``AncientKRF.Harnack.point_bounds,
    ``AncientKRF.Harnack.energy_eq,
    ``AncientKRF.Harnack.energy_frame,
    ``AncientKRF.Harnack.Represents.bound,
    ``AncientKRF.Harnack.Controlled.bound,
    ``AncientKRF.Harnack.controlled_of_inner,
    ``AncientKRF.Harnack.ip_eval,
    ``AncientKRF.Harnack.euclidean,
    ``AncientKRF.Harnack.clock_origin,
    ``AncientKRF.Harnack.clock_elapsed,
    ``AncientKRF.Harnack.system_compatible,
    ``AncientKRF.Harnack.system_nonneg,
    ``AncientKRF.Harnack.RawBounds.tests,
    ``AncientKRF.Harnack.mBar_eval,
    ``AncientKRF.Harnack.mForm_decompose,
    ``AncientKRF.Harnack.k_component,
    ``AncientKRF.Harnack.controlled,
    ``AncientKRF.Harnack.k_vector,
    ``AncientKRF.Harnack.geometric_strict,
    ``AncientKRF.Harnack.shi,
    ``AncientKRF.Harnack.system_bounds
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.Harnack.geometric_strict
#print axioms AncientKRF.Harnack.energy_frame
#print axioms AncientKRF.Harnack.system_bounds
#print axioms AncientKRF.Harnack.shi
#print axioms AncientKRF.Harnack.point_bounds
#print axioms AncientKRF.Harnack.RawBounds.tests
#print axioms AncientKRF.Harnack.system_nonneg
#print axioms DifferentialGeometry.RicciFlow.hamilton_unshifted_coefficients_bound_on_slab
