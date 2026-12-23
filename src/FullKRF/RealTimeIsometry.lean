import FullKRF.RealCanonical

/-! # The normalized slices are isometric across all negative times -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}
open DifferentialGeometry.RicciFlow.Soliton
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
variable [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)]
    {S : SolutionFamily (I := 𝓡 n) (M := M)} {a b : ℝ}

theorem CanonicalShrinking.compare_forward (h : CanonicalShrinking S)
    (ha : 0 < a) (hb : 0 < b) (hle : b ≤ a) :
    ∃ e : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M,
      pullbackMetricCross (scaleMetric a⁻¹ (inv_pos.mpr ha) (S.metric (-a))) e =
        scaleMetric b⁻¹ (inv_pos.mpr hb) (S.metric (-b)) := by
  obtain ⟨f,hf,hc,he⟩ := h a ha
  have ht := he (-b) ⟨neg_le_neg hle,neg_lt_zero.mpr hb⟩
  have hscale : 1 - a⁻¹ * (-b - -a) = b/a := by field_simp; ring
  have hdom : (-b - -a) ∈ canonicalTimeDomain a⁻¹ :=
    mem_canonicalTimeDomain_iff.mpr (hscale.symm ▸ div_pos hb ha)
  rw [canonicalMetricFamily_eq _ _ _ _ _ hdom] at ht
  let e := canonicalFlowDiffeomorph (S.metric (-a)) f a⁻¹ hc hf.unscale
    (canonicalFlowParameter a⁻¹ (-b - -a))
  refine ⟨e,?_⟩
  rw [ht]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [pullbackMetricCross_inner,scaleMetric_inner,scaleMetric_inner]
  unfold canonicalMetric
  rw [pullbackMetric_inner,scaleMetric_inner,hscale]
  change a⁻¹ * _ = b⁻¹ * (b/a * (S.metric (-a)).inner (e x)
    (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w))
  field_simp

theorem CanonicalShrinking.compare (h : CanonicalShrinking S)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ e : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M,
      pullbackMetricCross (scaleMetric a⁻¹ (inv_pos.mpr ha) (S.metric (-a))) e =
        scaleMetric b⁻¹ (inv_pos.mpr hb) (S.metric (-b)) := by
  rcases le_total b a with hle|hle
  · exact h.compare_forward ha hb hle
  obtain ⟨e,he⟩ := h.compare_forward hb ha hle
  refine ⟨e.symm,?_⟩
  rw [← he,pullbackMetricCross_trans,Diffeomorph.symm_trans_self,pullbackMetricCross_refl]

theorem CanonicalShrinking.at_one (h : CanonicalShrinking S) (hb : 0 < b) :
    ∃ e : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M,
      pullbackMetricCross (S.metric (-1)) e =
        scaleMetric b⁻¹ (inv_pos.mpr hb) (S.metric (-b)) := by
  obtain ⟨e,he⟩ := h.compare zero_lt_one hb
  exact ⟨e,by simpa only [inv_one,scaleMetric_one_eq] using he⟩

end Paper
end AncientKRF
end
