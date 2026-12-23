import FullKRF.SpreadMetric
import KRFRank.PastBall

/-! # Uniform metric distortion over a Type-I time interval -/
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
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

theorem typeI_metric_steps (hi : F.IsTypeI) :
    ∃ D > (0:ℝ), ∀ B : ℝ, 1 ≤ B → ∀ s t : ℝ, s ≤ t → t ≤ 0 → t-s ≤ B*(1-t) →
      ∀ x, ∀ v : TangentSpace (𝓡 n) x, (F.S.metric s).inner x v v ≤
        Real.exp (D*B) * (F.S.metric t).inner x v v := by
  obtain ⟨K,hK,h⟩ := hi
  let D := 2*(n:ℝ)^2*K+1
  refine ⟨D,by unfold D; positivity,fun B hB s t hs ht hh x v => ?_⟩
  have hp : 0 < 1-t := by linarith
  have hc (r : ℝ) (hr : r ∈ Icc s t) :
      normSq0S (F.S.metric r) x 4 (F.S.rm04 r x) ≤ (K/(1-t))^2 := by
    have hu := hr.2.trans ht
    have hb := h r hu x
    rw [abs_of_nonpos hu,← sub_eq_add_neg] at hb
    have hv := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (hb.trans (div_le_div_of_nonneg_left hK.le hp (sub_le_sub_left hr.2 _))) 2
    rwa [Real.sq_sqrt (normSq0S_nonneg _ _ _ _)] at hv
  have hm := (metric_inner_exp_bounds_of_curvature_bound F.S F.onPast
    (fun _ hu => hu.2.trans ht) (fun _ hu => hu.2.trans_le ht) x hc
    ⟨le_rfl,hs⟩ ⟨hs,le_rfl⟩ v).2
  rw [Real.sqrt_sq (div_pos hK hp).le,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hs),
    finrank_euclideanSpace_fin] at hm
  refine hm.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (metric_inner_self_nonneg _ _ _))
  apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
  unfold D
  field_simp
  nlinarith

end Paper
end AncientKRF
end
