import KRFFlat.Radial
import KRFFlat.Directional

/-! # Local existence of parallel sections in curvature nullity. -/
noncomputable section
open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial
namespace AncientKRF.Flat
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
variable {g : SmoothRiemannianMetric I M} {K : Subspaces I M}
variable [T2Space (TangentBundle I M)]
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Curvature

def Nullity (g : SmoothRiemannianMetric I M) (K : Subspaces I M) : Prop :=
  ∀ x v, v ∈ K x → ∀ a b, riemannOp (leviCivitaConnection g) x a b v = 0

theorem radial_seed (inv : Invariant g K) (p : M) (v : TangentSpace I p) (hv : v ∈ K p) :
    ∃ X : SmoothField I M, X p = v ∧
      ∀ᶠ y in 𝓝 p, X y ∈ K y ∧ leviCivitaConnection g X y (euler (normalChartAt g p) y) = 0 := by
  obtain ⟨_,Y,_,_,he⟩ := exists_localized_radial_transport_sections g p (fun _ : Unit => v)
  let X := Y ()
  have h : ∀ᶠ y in 𝓝 p, X y = radialTransportSection g p v y :=
    he.mono (fun _ a => a ())
  have h0 : X p = v := h.self_of_nhds.trans (radialTransportSection_center g p v 0
    (by change ‖(0:E)‖ < _; rw [norm_zero]; exact Geodesic.radialRadius_pos g p))
  refine ⟨X,h0,?_⟩
  let e := normalChartAt g p
  have hp := normalChartAt_source g p
  have ep := normalChartAt_centre g p
  have ec : ContinuousAt e p := e.contMDiffOn_toFun.continuousOn.continuousAt
    (e.open_source.mem_nhds hp)
  have c : ContinuousAt (fun y => ‖(2:ℝ) • e y‖) p := (continuousAt_const.smul ec).norm
  have n : ∀ᶠ y in 𝓝 p, ‖(2:ℝ) • e y‖ < Geodesic.radialRadius g p :=
    c.eventually (gt_mem_nhds (by
      change ‖(2:ℝ) • e p‖ < _
      rw [show e p = 0 from ep, smul_zero, norm_zero]
      exact Geodesic.radialRadius_pos g p))
  filter_upwards [e.open_source.mem_nhds hp, n, small_rays hp ep (eventually_eventually_nhds.mpr h)]
    with y hy ny ay
  exact radial_value inv p v X (by rwa [h0]) hy ny ay

theorem local_parallel (inv : Invariant g K) (curv : Nullity g K)
    (p : M) (v : TangentSpace I p) (hv : v ∈ K p) :
    ∃ X : SmoothField I M, X p = v ∧
      ∀ᶠ y in 𝓝 p, X y ∈ K y ∧ ∀ w, leviCivitaConnection g X y w = 0 := by
  obtain ⟨X,start,cond⟩ := radial_seed inv p v hv
  let e := normalChartAt g p
  have good : ∀ᶠ z in 𝓝 p, z ∈ radialTransportSectionDomain g p ∧
      X z ∈ K z ∧ leviCivitaConnection g X z (euler e z) = 0 :=
    ((radialTransportSectionDomain_isOpen g p).eventually_mem
      (mem_radialTransportSectionDomain_self g p)).and cond
  let F := fun u => energy g X (localFrame e u)
  have h : ∀ᶠ z in 𝓝 p, ∀ u : E, MDifferentiableAt I 𝓘(ℝ,ℝ) (F u) z ∧
      mfderiv I 𝓘(ℝ,ℝ) (F u) z (euler e z) = (-2:ℝ) * F u z := by
    filter_upwards [eventually_eventually_nhds.mpr good] with z hz
    intro u
    have d := energy_radial (g := g) (x := z) X (euler e) (localFrame e u)
      (hz.mono fun _ a => euler_smooth (e := e) a.1.1 (normal_smooth g p a.1))
      (hz.mono fun _ a => frame_smooth (e := e) a.1.1 (normal_smooth g p a.1) u)
      (hz.mono fun _ a => a.2.2)
      (euler_bracket (normal_smooth g p hz.self_of_nhds.1) u)
      (curv z (X z) hz.self_of_nhds.2.1 _ _)
    exact ⟨d.1.mdifferentiableAt (by simp),d.2⟩
  refine ⟨X,start,?_⟩
  filter_upwards [good,small_rays_vanish (normalChartAt_source g p)
    (normalChartAt_centre g p) h] with y hy z
  refine ⟨hy.2.1,fun w => ?_⟩
  let u : E := mfderiv I 𝓘(ℝ,E) e y w
  have eq : localFrame e u y = w :=
    (chart_deriv_inv (e := e) hy.1.1).inverse_apply_eq.mpr rfl
  by_contra ne
  have pos := g.pos y _ ne
  have van := z u
  unfold F energy at van
  rw [eq] at van
  exact pos.ne' van

end AncientKRF.Flat
