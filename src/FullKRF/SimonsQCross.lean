import FullKRF.SimonsQFixed
import FullKRF.SimonsQCurvature
import FullKRF.SimonsQBilinear

/-! # The Einstein cross term with a curvature tensor fixed by the infinitesimal action -/
noncomputable section
namespace AncientKRF.Paper.Simons
open Rigidity CurvatureTrace
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "EndV" => Module.End ℝ V
local notation "𝓡" => Rigidity.Operator V
variable {H : Submodule ℝ (Module.End ℝ V)}
    {R T : Rigidity.Operator V} {A B : Module.End ℝ V} {x y z w : V}
    {U : Submodule ℝ (Rigidity.Operator V)} {E : Submodule ℝ V}

namespace Reaction
variable {ι : Type*} [Fintype ι] {e : OrthonormalBasis ι ℝ V}
    {S : Rigidity.Operator V} {c : ℝ}

theorem flip_mixed (e : OrthonormalBasis ι ℝ V) (R S : 𝓡) (x y z w : V) :
    mixed e S R x y z w = -mixed e R S y x z w := by
  rw [mixed,mixed,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (R y (e i) w),real_inner_comm (R y (e i) z)]
  ring

theorem flip_product (hs : System H) (hr : Curvature H R) (ht : Curvature H S)
    (hf : ∀ a b, Fixes S (R a b)) (he : ric e R = c • (1 : EndV))
    (x y z w : V) :
    form (product e S R) x y z w =
      2*c * form S x y z w + (sqPart e S R x y z w - sqPart e S R z w x y) := by
  have hh := fixed_product hs hr ht hf he y x z w
  have hm : sqPart e R S y x z w = -sqPart e S R z w x y := by
    simp only [sqPart,hr.alt y x,LinearMap.neg_apply,inner_neg_right,
      Finset.sum_neg_distrib,real_inner_comm (S z w _)]
  have ha : form S y x z w = -form S x y z w := by
    rw [form,form,ht.alt y x,LinearMap.neg_apply,inner_neg_left]
  rw [form_product hs hr ht,ha,hm] at hh
  rw [form_product hs ht hr,flip_mixed]
  linarith only [hh]

theorem cross_form (hs : System H) (hr : Curvature H R) (ht : Curvature H S)
    (hf : ∀ a b, Fixes S (R a b)) (he : ric e R = c • (1 : EndV))
    (x y z w : V) :
    form (product e R S + product e S R) x y z w = 4*c * form S x y z w := by
  have ha : Curvature H (R+S) := (tensors H).add_mem hr ht
  have sym (T : 𝓡) (h : Curvature H T) (a b c d : V) :
      form T a b c d = form T c d a b := congrArg Neg.neg (h.swap a b c d)
  have hadd (P L : 𝓡) (a b c d : V) :
      form (P+L) a b c d = form P a b c d + form L a b c d := by
    simp only [form,LinearMap.add_apply,inner_add_left,neg_add]
  have hh := sym _ (curvature hs ha e) x y z w
  rw [add] at hh
  simp only [hadd,fixed_product hs hr ht hf he,flip_product hs hr ht hf he] at hh ⊢
  rw [sym _ (curvature hs hr e) x y z w,sym _ (curvature hs ht e) x y z w,
    sym _ ht x y z w] at hh
  rw [sym _ ht x y z w]
  linarith only [hh]

theorem cross (hs : System H) (hr : Curvature H R) (ht : Curvature H S)
    (hf : ∀ a b, Fixes S (R a b)) (he : ric e R = c • (1 : EndV)) :
    product e R S + product e S R = (4*c) • S := by
  ext x y z
  apply ext_inner_right ℝ
  intro w
  have hh := cross_form hs hr ht hf he x y z w
  rw [form,form,mul_neg,neg_inj] at hh
  rw [LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,real_inner_smul_left]
  exact hh

theorem fixed (hs : System H) (ht : Curvature H S)
    (hf : ∀ a b, Fixes S (S a b)) (he : ric e S = c • (1 : EndV)) :
    Q e S = (2*c) • S := by
  ext x y z
  apply ext_inner_right ℝ
  intro w
  have hh := fixed_product hs ht ht hf he x y z w
  rw [form,form,mul_neg,neg_inj] at hh
  rw [LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,real_inner_smul_left]
  exact hh

end Reaction

end AncientKRF.Paper.Simons
end
