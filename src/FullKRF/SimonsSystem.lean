import FullKRF.CurvatureStabilizer
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # An infinitesimal holonomy system and its normal spaces -/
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


structure System (H : Submodule ℝ EndV) : Prop where
  skew : ∀ ⦃A⦄, A ∈ H → ∀ x y : V, ⟪A x,y⟫ = -⟪x,A y⟫
  closed : ∀ ⦃A B⦄, A ∈ H → B ∈ H → A * B - B * A ∈ H

def Irreducible (H : Submodule ℝ EndV) :=
  ∀ E : Submodule ℝ V, (∀ ⦃A⦄, A ∈ H → ∀ ⦃x⦄, x ∈ E → A x ∈ E) →
    ∀ ⦃x⦄, x ∈ E → x ≠ 0 → ∀ y, y ∈ E

structure Curvature (H : Submodule ℝ EndV) (R : 𝓡) : Prop where
  mem : ∀ x y, R x y ∈ H
  alt : ∀ x y, R x y = -R y x
  cyclic : ∀ x y z, R x y z + R y z x + R z x y = 0
  swap : ∀ x y z w, ⟪R x y z,w⟫ = ⟪R z w x,y⟫

def orbit (H : Submodule ℝ EndV) (x : V) : Submodule ℝ V :=
  H.map (LinearMap.applyₗ x)

def normal (H : Submodule ℝ EndV) (x : V) : Submodule ℝ V := (orbit H x)ᗮ

def Nontransitive (H : Submodule ℝ EndV) :=
  ∃ x y : V, x ≠ 0 ∧ y ≠ 0 ∧ ⟪x,y⟫ = 0 ∧ y ∈ normal H x

theorem mem_normal : y ∈ normal H x ↔ ∀ A ∈ H, ⟪A x,y⟫ = 0 := by
  constructor
  · intro hy A ha
    exact hy _ ⟨A,ha,rfl⟩
  intro h z hz
  obtain ⟨A,ha,rfl⟩ := hz
  exact h A ha

theorem System.self (h : System H) (x : V) : x ∈ normal H x := by
  refine mem_normal.mpr fun A ha => ?_
  have hh := h.skew ha x x
  rw [real_inner_comm (A x)] at hh
  linarith

theorem System.symm (h : System H) (hy : y ∈ normal H x) : x ∈ normal H y := by
  refine mem_normal.mpr fun A ha => ?_
  rw [h.skew ha,real_inner_comm (A x),mem_normal.mp hy A ha,neg_zero]

theorem System.differential (h : System H) (hy : y ∈ normal H x) (ha : A ∈ H) (hb : B ∈ H) :
    ⟪B (A x),y⟫ + ⟪B x,A y⟫ = 0 := by
  have hh := mem_normal.mp hy _ (h.closed hb ha)
  simpa only [LinearMap.sub_apply,mul_apply_eq_comp,inner_sub_left,h.skew ha,sub_neg_eq_add] using hh

theorem Curvature.vanish (h : Curvature H R) (hy : y ∈ normal H x) : R x y = 0 := by
  ext z
  apply ext_inner_right ℝ
  intro w
  rw [h.swap,LinearMap.zero_apply,inner_zero_left]
  exact mem_normal.mp hy _ (h.mem z w)

theorem Curvature.diff (h : Curvature H R) (hs : System H) (hy : y ∈ normal H x)
    (ha : A ∈ H) : R (A x) y + R x (A y) = 0 := by
  ext z
  apply ext_inner_right ℝ
  intro w
  rw [LinearMap.add_apply,inner_add_left,h.swap,h.swap x (A y),LinearMap.zero_apply,inner_zero_left]
  exact hs.differential hy ha (h.mem z w)


end AncientKRF.Paper.Simons
end
