import FullKRF.SimonsAction

/-! # The algebraic curvature operators with image in a fixed skew Lie algebra form a stable subspace -/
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


def tensors (H : Submodule ℝ EndV) : Submodule ℝ 𝓡 where
  carrier := {R | Curvature H R}
  zero_mem' := by
    refine ⟨fun _ _ => H.zero_mem,?_,?_,?_⟩ <;> intros <;> simp
  add_mem' := by
    intro P Q hp hq
    change Curvature H P at hp
    change Curvature H Q at hq
    refine ⟨fun x y => H.add_mem (hp.mem x y) (hq.mem x y),?_,?_,?_⟩
    · intro x y
      simp only [LinearMap.add_apply,hp.alt x y,hq.alt x y,neg_add]
    · intro x y z
      simp only [LinearMap.add_apply]
      linear_combination (norm := abel) hp.cyclic x y z + hq.cyclic x y z
    intro x y z w
    simp only [LinearMap.add_apply,inner_add_left,hp.swap x y,hq.swap x y]
  smul_mem' := by
    intro c P hp
    change Curvature H P at hp
    refine ⟨fun x y => H.smul_mem c (hp.mem x y),?_,?_,?_⟩
    · intro x y
      simp only [LinearMap.smul_apply,hp.alt x y,smul_neg]
    · intro x y z
      simp only [LinearMap.smul_apply,← smul_add,hp.cyclic,smul_zero]
    intro x y z w
    simp only [LinearMap.smul_apply,real_inner_smul_left,hp.swap x y]

theorem act_inner (h : System H) (ha : A ∈ H) (R : 𝓡) (x y z w : V) :
    ⟪act A R x y z,w⟫ =
      -⟪R x y z,A w⟫ - ⟪R x y (A z),w⟫ - ⟪R (A x) y z,w⟫ - ⟪R x (A y) z,w⟫ := by
  simp only [act_eval,inner_sub_left,h.skew ha]

theorem System.family (h : System H) : Family H (tensors H) := by
  refine ⟨fun _ hR => hR,?_⟩
  intro A ha R hR
  change Curvature H R at hR
  refine ⟨fun x y => H.sub_mem (H.sub_mem (h.closed ha (hR.mem x y)) (hR.mem _ _))
    (hR.mem _ _),?_,?_,?_⟩
  · intro x y
    ext z
    simp only [LinearMap.neg_apply,act_eval,hR.alt x y,hR.alt (A x) y,hR.alt x (A y),map_neg]
    abel
  · intro x y z
    simp only [act_eval]
    have he := congrArg A (hR.cyclic x y z)
    simp only [map_add,map_zero] at he
    linear_combination (norm := abel) he - hR.cyclic (A x) y z - hR.cyclic x (A y) z -
      hR.cyclic x y (A z)
  intro x y z w
  rw [act_inner h ha,act_inner h ha,hR.swap x y z (A w),hR.swap x y (A z) w,
    hR.swap (A x) y z w,hR.swap x (A y) z w]
  ring


end AncientKRF.Paper.Simons
end
