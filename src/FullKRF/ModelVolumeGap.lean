import FullKRF.RealData

/-! # A volume ratio lower bound contradicts a deficit of one real dimension -/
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

theorem volume_gap {d : ℕ} {V R : ℝ → ℝ} (hk : 0 < κ)
    (hb : ∀ T : ℝ, 0 < T → 2*T * R T ≤ d)
    (hu : ∀ T : ℝ, 1 ≤ T → (V T)^2 ≤ (V 1)^2 * T^d)
    (hl : ∀ T : ℝ, 0 < T → ∀ r : ℝ, 0 < r → R T ≤ 1/r^2 → κ*r^(d+1) ≤ V T) :
    False := by
  let A : ℝ := d + 1
  have ha : 1 ≤ A := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hp := zero_lt_one.trans_le ha
  obtain ⟨r,hr⟩ := exists_gt (max (1:ℝ) ((V 1)^2 * A^d / κ^2))
  obtain ⟨hr1,hr2⟩ := max_lt_iff.mp hr
  have hr0 := zero_lt_one.trans hr1
  have hr3 : r ≤ r^2 := by nlinarith
  let T := A*r^2
  have ht : 1 ≤ T := one_le_mul_of_one_le_of_one_le ha (hr1.le.trans hr3)
  have ht0 := zero_lt_one.trans_le ht
  have hsc : R T ≤ 1/r^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hr0)).mpr
    apply le_of_mul_le_mul_left _ (show 0 < 2*A by positivity)
    have hm : (d:ℝ) ≤ 2*A := by unfold A; linarith
    calc
      _ = 2*T * R T := by unfold T; ring
      _ ≤ _ := (hb T ht0).trans (by linarith)
  have hlo := pow_le_pow_left₀ (by positivity) (hl T ht0 r hr0 hsc) 2
  have hhi : (V 1)^2 * A^d < κ^2 * r^2 := by
    have h := (div_lt_iff₀ (sq_pos_of_pos hk)).mp hr2
    rw [mul_comm r] at h
    exact h.trans_le (mul_le_mul_of_nonneg_left hr3 (sq_nonneg _))
  apply (hlo.trans (hu T ht)).not_gt
  calc
    _ = ((V 1)^2 * A^d) * (r^2)^d := by unfold T; rw [mul_pow,mul_assoc]
    _ < (κ^2 * r^2) * (r^2)^d := mul_lt_mul_of_pos_right hhi (by positivity)
    _ = _ := by rw [pow_succ r d,← pow_mul r 2 d,mul_comm 2 d,pow_mul]; ring

end Paper
end AncientKRF
end
