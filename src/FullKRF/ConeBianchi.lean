import FullKRF.ConeCross
import FullKRF.PicComplex

/-! # The complex Bianchi identity in any real frame -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

open DifferentialGeometry.Geometry.Curvature
namespace Pinching
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → V → V → V → ℝ}

theorem complex_bianchi (h : IsAlgCurvForm T) (a b c d : V × V) :
    extendCurvature T a b c d - extendCurvature T a d c b + extendCurvature T a c d b = 0 := by
  have he (x y z w : V) : T x y z w = T x w z y - T x z w y := by
    have hh := h.bianchi x y z w
    rw [h.pair_swap y z,h.anti_first z x] at hh
    have hs (p q r s : V) : T p q r s = -T p q s r := by
      rw [h.pair_swap,h.anti_first r s,h.pair_swap s r]
    rw [hs x w y z,hs x z y w] at hh
    linarith only [hh]
  simp only [extendCurvature,extendPair,he a.1 b.1,he a.1 b.2,he a.2 b.1,he a.2 b.2,
    Complex.ofReal_sub]
  apply Complex.ext <;> simp <;> ring

theorem frame_bianchi (e : ι → V) (h : IsAlgCurvForm T) : Bianchi (frame e T h) :=
  fun _ _ _ _ => complex_bianchi h _ _ _ _

end Pinching

end AncientKRF.Paper.Isotropic
end
