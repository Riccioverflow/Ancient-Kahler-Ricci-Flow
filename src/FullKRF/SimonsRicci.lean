import FullKRF.SimonsSkew

/-! # The Ricci endomorphism commutes with every skew action fixing curvature -/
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


variable {ι : Type*} [Fintype ι]

def ric (e : OrthonormalBasis ι ℝ V) (R : 𝓡) : EndV :=
  ∑ i, (R.flip (e i)).flip (e i)

theorem ric_apply (e : OrthonormalBasis ι ℝ V) (R : 𝓡) (x : V) :
    ric e R x = ∑ i, R x (e i) (e i) := by
  rw [ric,LinearMap.sum_apply]
  rfl

theorem Curvature.ric_symm (h : Curvature H R) (hs : System H) (e : OrthonormalBasis ι ℝ V) :
    (ric e R).IsSymmetric := by
  intro x y
  rw [real_inner_comm (ric e R y),ric_apply,ric_apply,sum_inner,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb := congrArg (fun v => ⟪v,e i⟫) (h.cyclic x y (e i))
  have hz : ⟪R x y (e i),e i⟫ = 0 := by
    have hh := hs.skew (h.mem x y) (e i) (e i)
    rw [real_inner_comm (R x y (e i))] at hh
    linarith
  rw [h.swap x (e i),h.swap y (e i),h.alt (e i) y,LinearMap.neg_apply,inner_neg_left]
  simp only [inner_add_left,inner_zero_left,hz] at hb
  linarith only [hb]

theorem Curvature.cross_sum (h : Curvature H R) (hs : System H) (ha : A ∈ H)
    (e : OrthonormalBasis ι ℝ V) (x : V) :
    (∑ i, R x (A (e i)) (e i)) + (∑ i, R x (e i) (A (e i))) = 0 := by
  apply ext_inner_right ℝ
  intro z
  rw [inner_add_left,sum_inner,sum_inner,inner_zero_left]
  have he (u v : V) : ⟪R x u v,z⟫ = -⟪R x u z,v⟫ := by
    rw [hs.skew (h.mem x u),real_inner_comm (R x u z)]
  simp only [he, Finset.sum_neg_distrib]
  rw [← neg_add,neg_eq_zero]
  exact skew_sum hs ha e ((R x).flip z) 1

theorem Curvature.ric_comm (h : Curvature H R) (hs : System H) (ha : A ∈ H)
    (hf : Fixes R A) (e : OrthonormalBasis ι ℝ V) (x : V) : A (ric e R x) = ric e R (A x) := by
  have he (i) : A (R x (e i) (e i)) = R (A x) (e i) (e i) +
      R x (A (e i)) (e i) + R x (e i) (A (e i)) := by
    exact sub_eq_iff_eq_add.mp (DFunLike.congr_fun (hf x (e i)) (e i))
  rw [ric_apply,ric_apply,map_sum]
  simp only [he,Finset.sum_add_distrib]
  rw [add_assoc,h.cross_sum hs ha,add_zero]


end AncientKRF.Paper.Simons
end
