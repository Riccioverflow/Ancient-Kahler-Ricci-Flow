import FullKRF.SimonsSystem

/-! # Common eigenvectors of the Jacobi endomorphisms of a normal pair -/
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


def jac (R : 𝓡) (x y : V) : EndV := (R x).flip y

theorem Curvature.exchange (h : Curvature H R) (hy : y ∈ normal H x) (z : V) :
    R y z x = R x z y := by
  have he := h.cyclic x y z
  rw [h.vanish hy,LinearMap.zero_apply,zero_add,h.alt z x,LinearMap.neg_apply,← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

theorem Curvature.symmetric (h : Curvature H R) (hy : y ∈ normal H x) :
    (jac R x y).IsSymmetric := by
  intro a b
  change ⟪R x a y,b⟫ = ⟪a,R x b y⟫
  rw [h.swap,h.exchange hy,real_inner_comm a]

theorem Curvature.linear (h : Curvature H R) (hs : System H) (hy : y ∈ normal H x)
    (ha : A ∈ H) : jac R x x (A y) = jac R x y (A x) := by
  have he := DFunLike.congr_fun (h.diff hs hy ha) x
  rw [LinearMap.add_apply,LinearMap.zero_apply,h.alt (A x) y,LinearMap.neg_apply,
    h.exchange hy,add_comm,← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

theorem Curvature.commute (h : Curvature H R) (hs : System H) (hy : y ∈ normal H x) :
    Commute (jac R x x) (jac R x y) := by
  apply LinearMap.ext
  intro a
  exact h.linear hs hy (h.mem x a)

variable [FiniteDimensional ℝ V]

theorem joint_vector (ha : A.IsSymmetric) (hb : B.IsSymmetric) (hc : Commute A B)
    (hx : A x ≠ 0) : ∃ u : V, ∃ r s : ℝ, A u = r • u ∧ B u = s • u ∧ A u ≠ 0 := by
  by_contra! hn
  have hf : ⊤ ≤ LinearMap.ker A := by
    rw [← LinearMap.IsSymmetric.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute ha hb hc]
    refine iSup_le fun r => iSup_le fun s => ?_
    intro u hu
    exact hn u r s (Module.End.mem_eigenspace_iff.mp hu.1) (Module.End.mem_eigenspace_iff.mp hu.2)
  exact hx (hf Submodule.mem_top)


end AncientKRF.Paper.Simons
end
