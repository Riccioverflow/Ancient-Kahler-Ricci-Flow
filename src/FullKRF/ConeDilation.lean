import FullKRF.ConePlanes
import FullKRF.ConeFloor

/-! # Homogeneity of the pinching tests and their reaction terms -/
noncomputable section
namespace AncientKRF.Paper.Isotropic.Pinching
open Filter Set Topology Matrix
open scoped ComplexConjugate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def dilate (r : ℝ) (R : Form ι) : Form ι where
  eval a b c d := (r : ℂ) * R.eval a b c d
  add₁ := by intros; rw [R.add₁,mul_add]
  smul₁ := by intros; rw [R.smul₁,mul_left_comm]
  skew := by intros; rw [R.skew,mul_neg]
  swap := by intros; rw [R.swap]
  real := by intros; rw [map_mul,Complex.conj_ofReal,R.real]

variable (r : ℝ) (R : Form ι) (l : ι → ℝ) (a b : Vec ι)

omit [Fintype ι] [DecidableEq ι] in
theorem dilate_bianchi (h : Bianchi R) : Bianchi (dilate r R) := by
  intro a b c d
  simp only [dilate,← mul_sub,← mul_add,h a b c d,mul_zero]

omit [DecidableEq ι] in
theorem dilate_diag : diag (r • l) a b = (r:ℂ) * diag l a b := by
  simp only [diag,act,dotProduct,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    Finset.mul_sum,mul_assoc]

theorem dilate_ric (h : ric R = diag l) : ric (dilate r R) = diag (r • l) := by
  funext a b
  rw [dilate_diag,← h]
  simp only [ric,dilate,Finset.mul_sum]

omit [DecidableEq ι] in
theorem dilate_tr : tr (r • l) = r * tr l := by
  simp only [tr,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

omit [Fintype ι] [DecidableEq ι] in
theorem dilate_sec : (dilate r R).sec a b = r * R.sec a b := by
  simp only [Form.sec,dilate,Complex.re_ofReal_mul]

omit [DecidableEq ι] in
theorem dilate_norm : tr ((r • l)^2) = r^2 * tr (l^2) := by
  simp only [tr,Pi.pow_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_pow]

theorem dilate_weighted : weighted (dilate r R) (r • l) a b =
    ((r^2 : ℝ) : ℂ) * weighted R l a b := by
  simp only [weighted,dilate,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_pow,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dilate_reaction : (dilate r R).reaction a b = r^2 * R.reaction a b := by
  have hh : q (dilate r R) (star a) (star b) a b =
      ((r^2 : ℝ) : ℂ) * q R (star a) (star b) a b := by
    simp only [q,sq,mix,dilate,Complex.ofReal_pow,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,mul_add,mul_sub]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [← q_sec,hh,Complex.re_ofReal_mul,q_sec]

end AncientKRF.Paper.Isotropic.Pinching
end
