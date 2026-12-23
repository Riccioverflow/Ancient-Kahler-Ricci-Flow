import FullKRF.PicPart
import FullKRF.PicReaction

/-! # The full real quadratic reaction in complex two-plane coordinates -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

open DifferentialGeometry.Geometry.Curvature
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → V → V → V → ℝ}

variable [DecidableEq ι] (e : ι → V) (h : IsAlgCurvForm T)

theorem frame_pair (z w : Vec ι) (i j : ι) :
    (frame e T h).eval z w (unit i) (unit j) =
      extendPair T (lift e z) (lift e w) (e i) (e j) := by
  simp only [frame,lift_unit,first_pair h]

theorem frame_cross (z w : Vec ι) (i j : ι) :
    (frame e T h).eval z (unit i) w (unit j) =
      interlace T (lift e z) (lift e w) (e i) (e j) := by
  simp only [frame,lift_unit,cross_pair h]

theorem frame_norm (z w : Vec ι) (i j : ι) :
    (extendPair T (lift e (star z)) (lift e (star w)) (e i) (e j) *
      extendPair T (lift e z) (lift e w) (e i) (e j)).re =
    ‖(frame e T h).eval (star z) (star w) (unit i) (unit j)‖^2 := by
  rw [← frame_pair e h,← frame_pair e h]
  have hr := (frame e T h).real (star z) (star w) (unit i) (unit j)
  rw [star_star,star_star,unit_real,unit_real] at hr
  rw [← hr,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]

theorem frame_reaction (z w : Vec ι) :
    (frame e T h).reaction z w = 2 * (extendCurvature (total e T)
      (starVec (lift e z)) (starVec (lift e w)) (lift e z) (lift e w)).re := by
  have hc := congrArg Complex.re (contracted e h (lift e (star z)) (lift e (star w))
    (lift e z) (lift e w))
  rw [Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero] at hc
  rw [← lift_star,← lift_star,hc]
  simp only [Form.reaction,Form.square,sharp,Form.gram,Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.of_apply,
    frame_cross e h,Complex.re_sum,Complex.add_re,frame_norm e h,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.mul_re 2,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]

end AncientKRF.Paper.Isotropic
end
