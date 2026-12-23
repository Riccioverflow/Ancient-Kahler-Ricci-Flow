import FullKRF.SimonsQTangent
import FullKRF.SimonsExpansion

/-! # Real evaluations on sums of two decomposable bivectors -/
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

open LinearMap
variable {ι : Type*} [Fintype ι] {c : ℝ} {S : Rigidity.Operator V}

def twoEval (A : EndV) (x y z w : V) : ℝ := ⟪A x,y⟫ + ⟪A z,w⟫

def twoWeight (R : 𝓡) (x y z w : V) : ℝ := -twoEval (R x y + R z w) x y z w

theorem Expansion.twoWeight_eq {P L : ι → Module.End ℝ V}
    (he : Expansion H R P L) (x y z w : V) :
    twoWeight R x y z w = ∑ i, -(twoEval (P i) x y z w * twoEval (L i) x y z w) := by
  simp only [twoWeight,twoEval,he.eq,LinearMap.add_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,inner_add_left,sum_inner,real_inner_smul_left,
    ← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

open DifferentialGeometry.Geometry.Curvature Isotropic Isotropic.Pinching Reaction

theorem twoWeight_score (e : OrthonormalBasis ι ℝ V) (p : Vec ι × Vec ι) (T : 𝓡) :
    let u := Isotropic.lift e p.1
    let v := Isotropic.lift e p.2
    score e p T = twoWeight T u.1 v.1 (-u.2) v.2 + twoWeight T u.1 v.2 u.2 v.1 := by
  let u := Isotropic.lift e p.1
  let v := Isotropic.lift e p.2
  change (extendCurvature (form T) (starVec u) (starVec v) u v).re =
    twoWeight T u.1 v.1 (-u.2) v.2 + twoWeight T u.1 v.2 u.2 v.1
  simp [extendCurvature,extendPair,starVec,twoWeight,twoEval,form,inner_add_left]
  ring

end AncientKRF.Paper.Simons
end
