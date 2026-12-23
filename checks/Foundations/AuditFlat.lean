import KRFFlat
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Flat.parallel_segment,
    ``AncientKRF.Flat.Sheets.open_iff,
    ``AncientKRF.Flat.Sheets.sec_cont,
    ``AncientKRF.Flat.Sheets.proj_cont,
    ``AncientKRF.Flat.Sheets.sheet_value,
    ``AncientKRF.Flat.Sheets.sheet_open,
    ``AncientKRF.Flat.chart_smooth,
    ``AncientKRF.Flat.normal_smooth,
    ``AncientKRF.Flat.Sheets.covering,
    ``AncientKRF.Flat.Sheets.global,
    ``AncientKRF.Flat.energy_radial,
    ``AncientKRF.Flat.localize,
    ``AncientKRF.Flat.smooth_energy,
    ``AncientKRF.Flat.energy_radial_global,
    ``AncientKRF.Flat.chart_deriv_inv,
    ``AncientKRF.Flat.frame_smooth,
    ``AncientKRF.Flat.euler_smooth,
    ``AncientKRF.Flat.euler_bracket,
    ``AncientKRF.PeakFlow.fixed_directions,
    ``AncientKRF.AncientFlow.KappaSolution.peak_fixed_directions,
    ``AncientKRF.Flat.frame_of_basis,
    ``AncientKRF.Flat.local_frame,
    ``AncientKRF.Flat.evaluation_bijective,
    ``AncientKRF.Flat.agree,
    ``AncientKRF.Flat.global_parallel,
    ``AncientKRF.Flat.glue,
    ``AncientKRF.Flat.radial_seed,
    ``AncientKRF.Flat.local_parallel,
    ``AncientKRF.Flat.radial_value,
    ``AncientKRF.Flat.mfderiv_curve,
    ``AncientKRF.Flat.euler_velocity,
    ``AncientKRF.Flat.radial_ode_zero,
    ``AncientKRF.Flat.vanish_along,
    ``AncientKRF.Flat.small_rays,
    ``AncientKRF.Flat.chart_ray,
    ``AncientKRF.Flat.small_rays_vanish,
    ``AncientKRF.ParallelRicciKernel.extends_null,
    ``AncientKRF.EternalKappaSolution.common_kernel
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.AncientFlow.KappaSolution.peak_fixed_directions
#print axioms AncientKRF.EternalKappaSolution.common_kernel
#print axioms AncientKRF.ParallelRicciKernel.extends_null
#print axioms AncientKRF.Flat.global_parallel
#print axioms AncientKRF.Flat.glue
#print axioms AncientKRF.Flat.local_parallel
#print axioms AncientKRF.Flat.radial_seed
#print axioms AncientKRF.Flat.energy_radial_global
#print axioms AncientKRF.Flat.Sheets.global
#print axioms IsCoveringMap.existsUnique_continuousMap_lifts
#print axioms DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial.radialTransportSection_covDerivAlong_center_zero
#print axioms DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial.exists_localized_radial_transport_sections
