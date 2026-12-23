import FullKRF.PicGram
import FullKRF.RealData

/-! # Real and imaginary parts of complex frame expansions -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

open DifferentialGeometry.Geometry.Curvature
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → V → V → V → ℝ}


def lift (e : ι → V) (z : Vec ι) : V × V :=
  (∑ i, (z i).re • e i, ∑ i, (z i).im • e i)

theorem lift_add (e : ι → V) (z w : Vec ι) : lift e (z+w) = lift e z + lift e w := by
  simp [lift,add_smul,Finset.sum_add_distrib]

theorem lift_star (e : ι → V) (z : Vec ι) : lift e (star z) = starVec (lift e z) := by
  simp [lift,starVec,Finset.sum_neg_distrib]

theorem lift_smul (e : ι → V) (z : Vec ι) (r : ℂ) :
    lift e (r • z) = (r.re • (lift e z).1 + (-r.im) • (lift e z).2,
      r.re • (lift e z).2 + r.im • (lift e z).1) := by
  simp [lift,Complex.mul_re,Complex.mul_im,add_smul,Finset.sum_add_distrib,
    Finset.smul_sum,smul_smul,sub_eq_add_neg]

theorem lift_unit [DecidableEq ι] (e : ι → V) (i : ι) :
    lift e (unit i) = (e i,0) := by
  simp [lift,unit,Pi.single_apply,ite_smul,apply_ite Complex.re,apply_ite Complex.im]

omit [Fintype ι]

theorem ext_add (h : IsAlgCurvForm T) (x y b c d : V × V) :
    extendCurvature T (x+y) b c d =
      extendCurvature T x b c d + extendCurvature T y b c d := by
  simp only [extendCurvature,extendPair,Prod.fst_add,Prod.snd_add,h.add_left,Complex.ofReal_add]
  ring

theorem ext_smul (h : IsAlgCurvForm T) (r : ℂ) (x b c d : V × V) :
    extendCurvature T (r.re • x.1 + (-r.im) • x.2, r.re • x.2 + r.im • x.1) b c d =
      r * extendCurvature T x b c d := by
  simp only [extendCurvature,extendPair,h.add_left,h.smul_left]
  apply Complex.ext <;> simp <;> ring

theorem ext_skew (h : IsAlgCurvForm T) (a b c d : V × V) :
    extendCurvature T a b c d = -extendCurvature T b a c d := by
  have he (x y : V) : extendPair T a b x y = -extendPair T b a x y := by
    simp only [extendPair,h.anti_first a.1 b.1,h.anti_first a.2 b.2,h.anti_first a.1 b.2,
      h.anti_first a.2 b.1,Complex.ofReal_neg]
    ring
  simp only [extendCurvature,he]
  ring

theorem ext_swap (h : IsAlgCurvForm T) (a b c d : V × V) :
    extendCurvature T a b c d = extendCurvature T c d a b := by
  simp only [extendCurvature,extendPair,h.pair_swap a.1 b.1,h.pair_swap a.1 b.2,
    h.pair_swap a.2 b.1,h.pair_swap a.2 b.2]
  ring

end AncientKRF.Paper.Isotropic
end
