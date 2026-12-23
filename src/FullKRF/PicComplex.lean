import FullKRF.PicLift

/-! # The complex curvature matrix and its contractions in real directions -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

open DifferentialGeometry.Geometry.Curvature
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → V → V → V → ℝ}

section Real
omit [Fintype ι]
variable (h : IsAlgCurvForm T)
include h

theorem neg₁ (a b c d : V) : T (-a) b c d = -T a b c d := by
  simpa using h.smul_left (-1) a b c d

theorem neg₂ (a b c d : V) : T a (-b) c d = -T a b c d := by
  rw [h.anti_first,neg₁ h,h.anti_first b a,neg_neg]

theorem neg₃ (a b c d : V) : T a b (-c) d = -T a b c d := by
  rw [h.pair_swap,neg₁ h,h.pair_swap c]

theorem neg₄ (a b c d : V) : T a b c (-d) = -T a b c d := by
  rw [h.pair_swap,neg₂ h,h.pair_swap c]

theorem ext_conj (a b c d : V × V) :
    conj (extendCurvature T a b c d) =
    extendCurvature T (starVec a) (starVec b) (starVec c) (starVec d) := by
  simp only [extendCurvature,extendPair,starVec,neg₁ h,neg₂ h,neg₃ h,neg₄ h,Complex.ofReal_neg,
    map_sub,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

theorem zero₁ (b c d : V) : T 0 b c d = 0 := by simpa using h.smul_left 0 0 b c d
theorem zero₂ (a c d : V) : T a 0 c d = 0 := by rw [h.anti_first,zero₁ h,neg_zero]
theorem zero₃ (a b d : V) : T a b 0 d = 0 := by rw [h.pair_swap,zero₁ h]
theorem zero₄ (a b c : V) : T a b c 0 = 0 := by rw [h.pair_swap,zero₂ h]

theorem first_pair (z w : V × V) (p q : V) :
    extendCurvature T z w (p,0) (q,0) = extendPair T z w p q := by
  simp [extendCurvature,extendPair,zero₃ h,zero₄ h]

def interlace (T : V → V → V → V → ℝ) (z w : V × V) (p q : V) :=
  extendPair (fun a b c d => T a c b d) z w p q

theorem cross_pair (z w : V × V) (p q : V) :
    extendCurvature T z (p,0) w (q,0) = interlace T z w p q := by
  simp [extendCurvature,extendPair,interlace,zero₂ h,zero₄ h]
  linear_combination (T z.2 p w.2 q:ℂ) * Complex.I_sq

theorem exchange_pair (z w : V × V) (p q : V) :
    interlace T w z p q = interlace T z w q p := by
  simp only [interlace,extendPair,h.pair_swap w.1 p,h.pair_swap w.2 p]
  ring

theorem alternating_pair (z w : V × V) (p q : V) :
    interlace T z w p q - interlace T z w q p = extendPair T z w p q := by
  have hh (a b : V) : T a b p q = T a p b q - T a q b p := by
    have hu := h.bianchi a b p q
    rw [h.anti_first p a,h.pair_swap b p] at hu
    linarith
  simp only [interlace,extendPair,hh z.1 w.1,hh z.1 w.2,hh z.2 w.1,hh z.2 w.2,
    Complex.ofReal_sub]
  ring

end Real

def frame (e : ι → V) (T : V → V → V → V → ℝ) (h : IsAlgCurvForm T) : Form ι where
  eval a b c d := extendCurvature T (lift e a) (lift e b) (lift e c) (lift e d)
  add₁ := by intros; rw [lift_add,ext_add h]
  smul₁ := by intros; rw [lift_smul,ext_smul h]
  skew := by intros; exact ext_skew h ..
  swap := by intros; exact ext_swap h ..
  real := by intros; simp only [ext_conj h,lift_star]

end AncientKRF.Paper.Isotropic
end
