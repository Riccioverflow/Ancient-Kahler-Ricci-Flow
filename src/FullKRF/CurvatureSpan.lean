import FullKRF.SkewTrace
import Mathlib.Tactic.Abel

/-! # The space spanned by the curvature operators and its commutator action -/
noncomputable section
namespace AncientKRF
namespace Paper
namespace CurvatureTrace

open LinearMap
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    (B : LinearMap.BilinForm ℝ V) {A : Module.End ℝ V}

variable (R : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V)


def span : Submodule ℝ (Module.End ℝ V) :=
  Submodule.span ℝ {C | ∃ x y, C = R x y}

theorem span_mem (x y : V) : R x y ∈ span R := Submodule.subset_span ⟨x,y,rfl⟩

def raise (x : V) : V →ₗ[ℝ] span R := (R x).codRestrict _ (span_mem R x)
def act (x : V) : span R →ₗ[ℝ] V := {
  toFun := fun C => C.val x
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl }

def action (x y : V) : Module.End ℝ (span R) :=
  (raise R y).comp (act R x) - (raise R x).comp (act R y)

def Invariant : Prop :=
  ∀ a b x y, R a b * R x y - R x y * R a b = R (R a b x) y + R x (R a b y)

theorem skew_span (hs : ∀ x y, Skew B (R x y)) (C : span R) :
    Skew B C.val := by
  refine Submodule.span_induction (p := fun T _ => Skew B T) ?_ ?_ ?_ ?_ C.property
  · rintro _ ⟨x,y,rfl⟩
    exact hs x y
  · intro u v
    simp
  · intro X Y _ _ hX hY u v
    simp [hX u v,hY u v,add_comm]
  · intro c X _ hX u v
    simp [hX u v]

theorem action_apply (ha : ∀ x y, R x y = -R y x) (hd : Invariant R)
    (x y : V) (C : span R) :
    (action R x y C).val = R x y * C.val - C.val * R x y := by
  change R y (C.val x) - R x (C.val y) = _
  have h : ∀ T ∈ span R, R y (T x) - R x (T y) = R x y * T - T * R x y := by
    intro T hT
    refine Submodule.span_induction (p := fun D _ =>
      R y (D x) - R x (D y) = R x y * D - D * R x y) ?_ ?_ ?_ ?_ hT
    · rintro _ ⟨a,b,rfl⟩
      rw [ha y (R a b x)]
      have hh := congrArg Neg.neg (hd a b x y)
      rw [neg_sub] at hh
      rw [hh]
      abel
    · simp
    · intro X Y _ _ hX hY
      simp only [LinearMap.add_apply,map_add,add_mul,mul_add]
      rw [add_sub_add_comm,hX,hY,add_sub_add_comm]
    · intro c X _ hX
      simp only [LinearMap.smul_apply,map_smul,smul_mul_assoc,mul_smul_comm,← smul_sub,hX]
  exact h _ C.property

end CurvatureTrace

end Paper
end AncientKRF
end
