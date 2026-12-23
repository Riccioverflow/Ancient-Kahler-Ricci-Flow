import KRFRank.PlaneAlgebra
import Mathlib.Analysis.Real.Sqrt

/-! # A bisectional curvature test on two complex lines -/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 800000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)

/-- Value of the curvature form on the difference of two complex lines.
The line vectors need not have unit length or be orthogonal. -/
def difference (T : V → V → V → V → ℝ) (J : V →ₗ[ℝ] V) (x y : V) : ℝ :=
  bisec T J x x + bisec T J y y - 2 * bisec T J x y

include h hom

theorem rotate (u : V) (r s : ℝ) (z w : V) :
    T (r • u + s • J u) (J (r • u + s • J u)) z w =
      (r^2 + s^2) * T u (J u) z w := by
  have hz (a : V) : T a a z w = 0 := by linarith only [h.skew a a z w]
  simp only [map_add,map_smul,h.square,h.add,h.add₂,hom,h.smul_second hom,h.neg₂,hz,
    h.skew (J u) u]
  ring

theorem rotate_difference (x y : V) (u r s : ℝ) (hu : u^2 = r^2 + s^2) :
    difference T J (u • x) (r • y + s • J y) =
      (r^2 + s^2)^2 * difference T J x y := by
  unfold difference
  rw [h.bisec_smul hom,h.b_symm x (u • x),h.bisec_smul hom,
    h.bisec_smul hom,h.b_symm (x := x) (y := r • y + s • J y),hu]
  unfold bisec
  rw [h.rotate hom,h.rotate hom,h.pair y (J y) (r • y + s • J y),
    h.rotate hom,h.pair y (J y) x]
  ring

omit hom in
theorem mixed_lower (bk : NonnegBK T J) (x y : V) :
    0 ≤ difference T J x y + 4 * T x y x y := by
  have ht := bk (x+y) (x-y)
  rw [h.opposite] at ht
  unfold difference
  linarith only [ht,h.b_sectional x y]

theorem mixed_minor (bk : NonnegBK T J) {x y : V} (hd : difference T J x y ≤ 0) :
    (T x y x (J y))^2 ≤ T x y x y * T x (J y) x (J y) := by
  have q (r : ℝ) : 0 ≤ T x y x y * (r*r) +
      2 * T x y x (J y) * r + T x (J y) x (J y) := by
    let u := Real.sqrt (r^2 + 1^2)
    have hu : u^2 = r^2 + 1^2 := Real.sq_sqrt (by positivity)
    have hp := h.mixed_lower bk (u • x) (r • y + (1:ℝ) • J y)
    rw [h.rotate_difference hom x y u r 1 hu,hom,h.pair x _ (u • x),hom] at hp
    have hv : 0 < u^2 := hu.symm ▸ (by positivity : 0 < r^2 + (1:ℝ)^2)
    have ht : 0 ≤ T x (r • y + J y) x (r • y + J y) := by
      rw [one_smul] at hp
      apply nonneg_of_mul_nonneg_right _ hv
      linarith only [hp, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (r^2 + (1:ℝ)^2)) hd]
    rw [h.add₂,h.smul_second hom,h.pair x y x (r • y + J y),h.pair x (J y) x (r • y + J y),
      h.add₂,h.add₂,h.smul_second hom,h.smul_second hom,h.pair x (J y) x y] at ht
    linarith only [ht]
  have hi := discrim_le_zero q
  unfold discrim at hi
  linarith only [hi]

end AncientKRF.KahlerIdentities
end
