import KRFSphere.Iteration

/-! # A four-point estimate on a convex set -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000


variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {S : Set E} {A : E → G} {K M r d : ℝ}

theorem four_point (hs : Convex ℝ S) (ha : ∀ p ∈ S, DifferentiableAt ℝ A p)
    (hb : ∀ p ∈ S, ‖fderiv ℝ A p‖ ≤ K) (hk : 0 ≤ K)
    (hl : ∀ p ∈ S, ∀ q ∈ S, ‖fderiv ℝ A p - fderiv ℝ A q‖ ≤ K * ‖p-q‖)
    {x y u v : E} (hx : x ∈ S) (hy : y ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (h₁ : ‖y-x‖ ≤ M) (h₂ : ‖v-u‖ ≤ M) (h₃ : ‖v-y‖ ≤ r)
    (h₄ : ‖(v-y) - (u-x)‖ ≤ d) :
    ‖(A v - A y) - (A u - A x)‖ ≤ K * M * r + K * d := by
  let a (t : ℝ) := y + t • (v-y)
  let b (t : ℝ) := x + t • (u-x)
  have hA {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : a t ∈ S := hs.add_smul_sub_mem hy hv ht
  have hB {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : b t ∈ S := hs.add_smul_sub_mem hx hu ht
  have he {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖a t - b t‖ ≤ M := by
    have h := (convex_closedBall (0:E) M).add_smul_sub_mem
      (mem_closedBall_zero_iff.mpr h₁) (mem_closedBall_zero_iff.mpr h₂) ht
    rw [show a t - b t = (y-x) + t • ((v-u) - (y-x)) by
      unfold a b; simp only [smul_sub]; abel]
    exact mem_closedBall_zero_iff.mp h
  let f (t : ℝ) := A (a t) - A (b t)
  let D (t : ℝ) := fderiv ℝ A (a t) (v-y) - fderiv ℝ A (b t) (u-x)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (D t) t := by
    have ha' : HasDerivAt a (v-y) t := by
      simpa only [a,one_smul] using (((hasDerivAt_id' t).smul_const (v-y)).const_add y)
    have hb' : HasDerivAt b (u-x) t := by
      simpa only [b,one_smul] using (((hasDerivAt_id' t).smul_const (u-x)).const_add x)
    exact ((ha _ (hA ht)).hasFDerivAt.comp_hasDerivAt t ha').sub
      ((ha _ (hB ht)).hasFDerivAt.comp_hasDerivAt t hb')
  have hM := (norm_nonneg _).trans h₁
  have hn (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖D t‖ ≤ K*M*r + K*d := by
    let P := fderiv ℝ A (a t)
    let Q := fderiv ℝ A (b t)
    have hm : ‖P-Q‖ ≤ K*M :=
      (hl _ (hA ht) _ (hB ht)).trans (mul_le_mul_of_nonneg_left (he ht) hk)
    have hq : ‖Q‖ ≤ K := hb _ (hB ht)
    rw [show D t = (P-Q) (v-y) + Q ((v-y)-(u-x)) by
      change P (v-y) - Q (u-x) = _
      simp only [sub_apply,map_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add
      (((P-Q).le_opNorm _).trans (mul_le_mul hm h₃ (norm_nonneg _) (by positivity)))
      ((Q.le_opNorm _).trans (mul_le_mul hq h₄ (norm_nonneg _) hk)))
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) hn (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
  rw [show f 1 = A v - A u by simp [f,a,b],show f 0 = A y - A x by simp [f,a,b],
    sub_zero,norm_one,mul_one] at h
  rwa [sub_sub_sub_comm]

end AncientKRF.Sphere.Dolbeault
end
