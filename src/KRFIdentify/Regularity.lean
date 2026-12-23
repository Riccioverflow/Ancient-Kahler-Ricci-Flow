import KRFIdentify.Coordinate
import DifferentialGeometry.Geometry.Metric.Pullback.Cross.Defs

/-! # Regularity of pointed metric identifications across different models -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Analysis.Calculus

namespace AncientKRF.Identify
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  {g : SmoothRiemannianMetric I M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NeZero (Module.finrank ℝ F)]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N] [T2Space (TangentBundle J N)]
  {h : SmoothRiemannianMetric J N}

open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

omit [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] in
theorem smooth_of_dist (hh : RiemannianMetricComplete h) (e : M ≃ₜ N)
    (he : ∀ x y, (riemannianEDistOf h (e x) (e y)).toReal =
      (riemannianEDistOf g x y).toReal) : ContMDiff I J ∞ e := by
  intro p
  obtain ⟨U,ho,hp,hs⟩ := smooth_distances g p
  let V := e.symm ⁻¹' U
  have hv : V ∈ 𝓝 (e p) :=
    (ho.preimage e.symm.continuous).mem_nhds (by simpa using hp)
  obtain ⟨s,L,hl⟩ := coordinates hh (e p) hv
  have hd (y : s) : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun x => distSq h y.val.val (e x)) p := by
    have h1 := (hs (e.symm y.val.val) y.val.property).contMDiffAt (ho.mem_nhds hp)
    apply h1.congr_of_eventuallyEq
    exact Eventually.of_forall fun x => by
      simp only [distSq, ← he, e.apply_symm_apply]
  have hD : ContMDiffAt I 𝓘(ℝ,↥s → ℝ) ∞ (fun x (y : s) => distSq h y.val.val (e x)) p :=
    contMDiffAt_pi_module_iff.mpr hd
  have hL := L.contMDiffAt.comp p hD
  apply (hl.contMDiffAt_localInverse.comp p hL).congr_of_eventuallyEq
  filter_upwards [e.continuous.continuousAt
    (hl.localInverse.open_target.mem_nhds hl.localInverse_mem_target)] with x hx
  exact (hl.localInverse_left_inv hx).symm

/-- Distance preservation suffices to transport a soliton through an
identification of two complete limits. No smoothness of the map is assumed. -/
theorem diffeomorph_of_dist (hg : RiemannianMetricComplete g)
    (hh : RiemannianMetricComplete h) (e : M ≃ₜ N)
    (he : ∀ x y, (riemannianEDistOf h (e x) (e y)).toReal =
      (riemannianEDistOf g x y).toReal) :
    ∃ Φ : M ≃ₘ⟮I,J⟯ N, (∀ x, Φ x = e x) ∧ pullbackMetricCross h Φ = g := by
  let Φ : M ≃ₘ⟮I,J⟯ N :=
    { toEquiv := e.toEquiv
      contMDiff_toFun := smooth_of_dist hh e he
      contMDiff_invFun := smooth_of_dist hg e.symm (h := g) (g := h)
        (fun x y => by rw [← he,e.apply_symm_apply,e.apply_symm_apply]) }
  refine ⟨Φ,fun _ => rfl,SmoothRiemannianMetric.ext_inner ?_⟩
  intro p v w
  rw [pullbackMetricCross_inner]
  have hd := Metric.Distance.inner_mfderiv_eq_mul_of_eventually_riemannian_distance_eq
    g h Φ p 1 (Φ.contMDiff.contMDiffAt.mdifferentiableAt (by decide))
    (Eventually.of_forall fun x => (he x p).trans (one_mul _).symm) v w
  simpa only [one_pow,one_mul] using hd

end AncientKRF.Identify
end
