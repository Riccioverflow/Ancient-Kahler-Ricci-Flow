import FullKRF.SimonsQProduct

/-! # Bilinearity and the quadratic translation identity -/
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

def bilinear (e : OrthonormalBasis ι ℝ V) : 𝓡 →ₗ[ℝ] 𝓡 →ₗ[ℝ] 𝓡 :=
  LinearMap.mk₂ ℝ (product e)
    (by
      intro P Q T
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      simp only [eval,LinearMap.add_apply,map_add,add_mul,mul_add,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [two_smul]
      abel)
    (by
      intro c P Q
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      simp only [eval,LinearMap.smul_apply,map_smul,smul_mul_assoc,mul_smul_comm,Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [two_smul,smul_sub,smul_neg,smul_add])
    (by
      intro P Q T
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      simp only [eval,LinearMap.add_apply,add_mul,mul_add,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [two_smul]
      abel)
    (by
      intro c P Q
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      simp only [eval,LinearMap.smul_apply,smul_mul_assoc,mul_smul_comm,Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [two_smul,smul_sub,smul_neg,smul_add])

theorem add (e : OrthonormalBasis ι ℝ V) (R S : 𝓡) :
    Q e (R+S) = Q e R + Q e S + (product e R S + product e S R) := by
  change bilinear e (R+S) (R+S) = bilinear e R R + bilinear e S S +
    (bilinear e R S + bilinear e S R)
  simp only [map_add,LinearMap.add_apply]
  abel

theorem shift (e : OrthonormalBasis ι ℝ V) (R S : 𝓡) (a : ℝ) :
    Q e (R-a • S) = Q e R - a • (product e R S + product e S R) + (a^2) • Q e S := by
  change bilinear e (R-a • S) (R-a • S) = bilinear e R R -
    a • (bilinear e R S + bilinear e S R) + (a^2) • bilinear e S S
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_sub,smul_add,
    smul_smul,pow_two]
  abel

end Reaction

end AncientKRF.Paper.Simons
end
