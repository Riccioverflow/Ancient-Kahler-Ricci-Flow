import FullKRF.PicDet

/-! # Space-form perturbations and Hermitian area -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

def mass (z : Vec ι) : ℝ := (star z ⬝ᵥ z).re

theorem mass_cast (z : Vec ι) : (mass z : ℂ) = star z ⬝ᵥ z := by
  exact Complex.conj_eq_iff_re.mp (IsSelfAdjoint.of_nonneg (dotProduct_star_self_nonneg z))

theorem mass_nonneg (z : Vec ι) : 0 ≤ mass z :=
  (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg z)).1

theorem mass_ne {z : Vec ι} (hz : z ≠ 0) : star z ⬝ᵥ z ≠ 0 :=
  mt dotProduct_star_self_eq_zero.mp hz

theorem mass_pos {z : Vec ι} (hz : z ≠ 0) : 0 < mass z := by
  apply (mass_nonneg _).lt_of_ne
  intro h
  exact mass_ne hz (by rw [← mass_cast,← h,Complex.ofReal_zero])

def space (ι : Type*) [Fintype ι] : Form ι where
  eval a b c d := (a ⬝ᵥ c)*(b ⬝ᵥ d) - (a ⬝ᵥ d)*(b ⬝ᵥ c)
  add₁ := by intros; simp only [add_dotProduct]; ring
  smul₁ := by intros; simp only [smul_dotProduct,smul_eq_mul]; ring
  skew := by intros; ring
  swap := by
    intro a b c d
    rw [dotProduct_comm a c,dotProduct_comm a d,dotProduct_comm b c,dotProduct_comm b d]
    ring
  real := by
    intro a b c d
    simp only [map_sub,map_mul,star_dotProduct_star,Complex.star_def]
    rw [dotProduct_comm a c,dotProduct_comm a d,dotProduct_comm b c,dotProduct_comm b d]

theorem space_sec (z w : Vec ι) :
    (space ι).sec z w = mass z * mass w - ‖star z ⬝ᵥ w‖^2 := by
  apply Complex.ofReal_injective
  rw [Form.sec_cast]
  change (star z ⬝ᵥ z)*(star w ⬝ᵥ w) - (star z ⬝ᵥ w)*(star w ⬝ᵥ z) = _
  push_cast
  rw [mass_cast,mass_cast,← Complex.mul_conj',star_dotProduct w z]
  rfl

namespace Form

def shift (R : Form ι) (δ : ℝ) : Form ι where
  eval a b c d := R.eval a b c d + δ * (space ι).eval a b c d
  add₁ := by intros; rw [R.add₁,(space ι).add₁]; ring
  smul₁ := by intros; rw [R.smul₁,(space ι).smul₁]; ring
  skew := by intro a b c d; rw [R.skew a b,(space ι).skew a b]; ring
  swap := by intro a b c d; rw [R.swap a b,(space ι).swap a b]
  real := by intros; rw [map_add,map_mul,Complex.conj_ofReal,R.real,(space ι).real]

theorem shift_sec (R : Form ι) (δ : ℝ) (z w : Vec ι) :
    (R.shift δ).sec z w =
      R.sec z w + δ * (mass z * mass w - ‖star z ⬝ᵥ w‖^2) := by
  rw [← space_sec]
  apply Complex.ofReal_injective
  push_cast
  rw [sec_cast,sec_cast,sec_cast]
  rfl

end Form

end AncientKRF.Paper.Isotropic
end
