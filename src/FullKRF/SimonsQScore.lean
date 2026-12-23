import FullKRF.SimonsQTotal
import FullKRF.ConeNormal
import FullKRF.ConeReaction

/-! # Linear evaluation on complex planes and compatibility with the matrix reaction -/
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
open DifferentialGeometry.Geometry.Curvature Isotropic Isotropic.Pinching
local notation "Pairs" => Vec ι × Vec ι

def score (e : OrthonormalBasis ι ℝ V) (p : Pairs) : 𝓡 →ₗ[ℝ] ℝ where
  toFun R := (extendCurvature (form R) (starVec (lift e p.1)) (starVec (lift e p.2))
    (lift e p.1) (lift e p.2)).re
  map_add' R T := by
    simp [extendCurvature,extendPair,form,LinearMap.add_apply,inner_add_left,
      Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.I_re,Complex.I_im]
    ring
  map_smul' a R := by
    simp [extendCurvature,extendPair,form,LinearMap.smul_apply,real_inner_smul_left,
      Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,smul_eq_mul]
    ring

theorem score_sec (hs : System H) (hr : Curvature H R)
    (e : OrthonormalBasis ι ℝ V) (z w : Vec ι) :
    score e (z,w) R = (frame e _ (alg hs hr)).sec z w := by
  simp only [score,LinearMap.coe_mk,AddHom.coe_mk,Form.sec,frame,lift_star]

theorem score_Q [DecidableEq ι] (hs : System H) (hr : Curvature H R)
    (e : OrthonormalBasis ι ℝ V) (z w : Vec ι) :
    score e (z,w) (Q e R) = (frame e _ (alg hs hr)).reaction z w := by
  rw [frame_reaction e (alg hs hr)]
  change (extendCurvature (form (Q e R)) _ _ _ _).re = _
  rw [total_Q hs hr]
  simp [extendCurvature,extendPair]
  ring

end Reaction

end AncientKRF.Paper.Simons
end
