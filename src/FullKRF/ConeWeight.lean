import FullKRF.PicGram
import FullKRF.PicArea

/-! # Kulkarni–Nomizu product with a real diagonal form -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

namespace Pinching

def act (h : ι → ℝ) (a : Vec ι) : Vec ι := fun i => (h i : ℂ) * a i
def diag (h : ι → ℝ) (a b : Vec ι) := act h a ⬝ᵥ b

def kn (A B : Vec ι → Vec ι → ℂ) (a b c d : Vec ι) : ℂ :=
  A a c * B b d + A b d * B a c - A a d * B b c - A b c * B a d

theorem diag_comm (h : ι → ℝ) (a b : Vec ι) : diag h a b = diag h b a := by
  simp only [diag,act,dotProduct]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem diag_real (h : ι → ℝ) (a b : Vec ι) :
    conj (diag h a b) = diag h (star a) (star b) := by
  simp [diag,act,dotProduct]

theorem diag_add (h : ι → ℝ) (a b c : Vec ι) :
    diag h (a+b) c = diag h a c + diag h b c := by
  simp only [diag,act,dotProduct,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

theorem diag_smul (h : ι → ℝ) (r : ℂ) (a b : Vec ι) :
    diag h (r • a) b = r * diag h a b := by
  simp only [diag,act,dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

def product (h : ι → ℝ) : Form ι where
  eval := kn (diag h) dotProduct
  add₁ := by intros; simp only [kn,diag_add,add_dotProduct]; ring
  smul₁ := by intros; simp only [kn,diag_smul,smul_dotProduct,smul_eq_mul]; ring
  skew := by intros; unfold kn; ring
  swap := by
    intro a b c d
    unfold kn
    rw [diag_comm h a c,diag_comm h b d,diag_comm h a d,diag_comm h b c,
      dotProduct_comm a c,dotProduct_comm b d,dotProduct_comm a d,dotProduct_comm b c]
    ring
  real := by
    intro a b c d
    simp only [kn,map_add,map_sub,map_mul,diag_real,star_dotProduct_star,Complex.star_def]
    rw [dotProduct_comm a c,dotProduct_comm b d,dotProduct_comm a d,dotProduct_comm b c]

variable [DecidableEq ι]
@[simp] theorem dot_unit (a : Vec ι) (i : ι) : a ⬝ᵥ unit i = a i := by simp [unit]
@[simp] theorem unit_dot (a : Vec ι) (i : ι) : unit i ⬝ᵥ a = a i := by rw [dotProduct_comm,dot_unit]
@[simp] theorem diag_unit (h : ι → ℝ) (a : Vec ι) (i : ι) :
    diag h a (unit i) = act h a i := dot_unit _ _
@[simp] theorem unit_diag (h : ι → ℝ) (a : Vec ι) (i : ι) :
    diag h (unit i) a = act h a i := by rw [diag_comm,diag_unit]

theorem diag_entry (h : ι → ℝ) (i j : ι) :
    diag h (unit i) (unit j) = if i = j then (h i : ℂ) else 0 := by
  by_cases h' : i = j <;> simp [act,unit,diag,dotProduct,Pi.single_apply,h',eq_comm]

end Pinching

end AncientKRF.Paper.Isotropic
end
