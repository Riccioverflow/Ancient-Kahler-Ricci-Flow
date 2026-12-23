/-
Adapted from Geometry/Comparison/Toponogov/Completion.lean of DifferentialGeometry.
Copyright 2026 The DifferentialGeometry contributors. Apache-2.0.
We reparametrize the minimizer from a single compact closed ball.
See DifferentialGeometry-LICENSE and DifferentialGeometry-NOTICE.
-/
import DifferentialGeometry.Geometry.Metric.Distance.CompactMinimizer
import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
import DifferentialGeometry.Geometry.Curve.Reparametrization
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.UpperSupport

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.Variation.Curve

namespace AncientKRF.Paper
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem smooth_geodesic_rescale
    (g : SmoothRiemannianMetric I M) (gamma : ℝ → M)
    (hsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma)
    (hgeo : IsGeodesicOn g gamma (Icc (0 : ℝ) 1))
    {L : ℝ} (hL : 0 < L)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      g.inner (gamma t) (mfderiv 𝓘(ℝ, ℝ) I gamma t 1)
        (mfderiv 𝓘(ℝ, ℝ) I gamma t 1) = L ^ 2) :
    let eta : ℝ → M := fun t => gamma (L⁻¹ * t + 0)
    ContMDiff 𝓘(ℝ, ℝ) I ∞ eta ∧ IsGeodesicOn g eta (Icc 0 L) ∧
      ∀ t ∈ Icc 0 L, g.inner (eta t) (mfderiv 𝓘(ℝ, ℝ) I eta t 1)
        (mfderiv 𝓘(ℝ, ℝ) I eta t 1) = 1 := by
  have harg {t : ℝ} (ht : t ∈ Icc 0 L) : L⁻¹ * t + 0 ∈ Icc (0 : ℝ) 1 := by
    rw [add_zero, inv_mul_eq_div]
    exact ⟨div_nonneg ht.1 hL.le, (div_le_one hL).mpr ht.2⟩
  refine ⟨hsmooth.comp ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff,
    fun t ht => isGeodesicOn_comp_affine (c := L⁻¹) (d := 0) hgeo t (harg ht), ?_⟩
  intro t ht
  have hd := mfderiv_comp_affine_apply_one t L⁻¹ 0
    (hsmooth.mdifferentiable (by decide)).mdifferentiableAt
  have hd' : mfderiv 𝓘(ℝ, ℝ) I (fun u => gamma (L⁻¹ * u + 0)) t 1 =
      L⁻¹ • mfderiv 𝓘(ℝ, ℝ) I gamma (L⁻¹ * t + 0) 1 := hd
  change g.inner (gamma (L⁻¹ * t + 0))
    (mfderiv 𝓘(ℝ, ℝ) I (fun u => gamma (L⁻¹ * u + 0)) t 1)
    (mfderiv 𝓘(ℝ, ℝ) I (fun u => gamma (L⁻¹ * u + 0)) t 1) = 1
  rw [hd', SmoothRiemannianMetric.metric_inner_smul_self, hspeed _ (harg ht), ← mul_pow, inv_mul_cancel₀ hL.ne', one_pow]


theorem compact_unit_segment [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
    [SigmaCompactSpace M] [T2Space M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) {x y : M}
    (hc : IsCompact (riemannianClosedBallOf g x 1))
    {L : ℝ} (he : L = (riemannianEDistOf g x y).toReal) (hL : 0 < L) (hd : L < 1) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ L = y ∧ ContMDiff 𝓘(ℝ,ℝ) I ∞ γ ∧
      IsGeodesicOn g γ (Icc 0 L) ∧
      ∀ t ∈ Icc 0 L, g.inner (γ t) (mfderiv 𝓘(ℝ,ℝ) I γ t 1)
        (mfderiv 𝓘(ℝ,ℝ) I γ t 1) = 1 := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : MetricSpace M := inducedMetricSpace g
  have hxy : dist x y = L := (inducedMetricSpace_dist g x y).trans he.symm
  have hk : IsCompact (Metric.closedBall x 1) := by
    convert hc using 1
    ext z
    change z ∈ Metric.closedBall x 1 ↔ riemannianEDistOf g x z ≤ ENNReal.ofReal 1
    rw [Metric.mem_closedBall',inducedMetricSpace_hmetric g x z,
      ENNReal.ofReal_le_ofReal_iff zero_le_one]
  obtain ⟨γ,h₀,h₁,hs,_,_,_,hg,hv⟩ := exists_smooth_geodesic_minimizer_of_isCompact_closedBall
    g (inducedMetricSpace_edist g) hk (hxy.trans_lt hd)
  rw [hxy] at hv
  refine ⟨fun t => γ (L⁻¹*t + 0),?_,?_,smooth_geodesic_rescale g γ hs hg hL hv⟩
  · simpa using h₀
  · simp [inv_mul_cancel₀ hL.ne',h₁]

omit [FiniteDimensional ℝ E] in
theorem unit_arc (g : SmoothRiemannianMetric I M) (γ : ℝ → M) {L a b : ℝ}
    (hu : ∀ t ∈ Icc 0 L, g.inner (γ t) (mfderiv 𝓘(ℝ,ℝ) I γ t 1)
        (mfderiv 𝓘(ℝ,ℝ) I γ t 1) = 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    arcLength g γ a b = b - a := by
  unfold arcLength
  calc
    _ = ∫ _t in a..b, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      change Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ,ℝ) I γ t 1)
        (mfderiv 𝓘(ℝ,ℝ) I γ t 1)) = 1
      rw [hu t ⟨ha.trans ht.1,ht.2.trans hb⟩,Real.sqrt_one]
    _ = b-a := by simp

end AncientKRF.Paper
end
