import FullKRF.TraceBound

/-! # The infinitesimal stabilizer of an algebraic curvature tensor -/
noncomputable section
namespace AncientKRF
namespace Paper
open LinearMap CurvatureTrace
namespace Rigidity

set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    {B : LinearMap.BilinForm ℝ V} {A D : Module.End ℝ V}
    {R T : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V}


abbrev Operator (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V

def Fixes (R : Operator V) (A : Module.End ℝ V) : Prop :=
  ∀ x y, A * R x y - R x y * A = R (A x) y + R x (A y)

structure Algebraic (B : LinearMap.BilinForm ℝ V) (R : Operator V) : Prop where
  skew : ∀ x y, Skew B (R x y)
  alt : ∀ x y, R x y = -R y x
  bianchi : ∀ x y z, R x y z + R y z x + R z x y = 0

structure SymmetricData (B : LinearMap.BilinForm ℝ V) (R : Operator V) (c : ℝ) : Prop
    extends Algebraic B R where
  invariant : Invariant R
  ricci : ∀ x y, trace ℝ V (ricEnd R x y) = c * B x y

theorem skew_sub (hA : Skew B A) (hD : Skew B D) : Skew B (A-D) := by
  intro x y
  simp only [LinearMap.sub_apply,map_sub,hA x y,hD x y]
  ring

theorem Fixes.sub (ha : Fixes R A) (hd : Fixes R D) : Fixes R (A-D) := by
  intro x y
  simp only [sub_mul,mul_sub,LinearMap.sub_apply,map_sub]
  rw [sub_sub_sub_comm,ha x y,hd x y]
  abel

theorem span_fixes (h : ∀ x y, Fixes T (R x y)) (ha : A ∈ CurvatureTrace.span R) :
    Fixes T A := by
  refine Submodule.span_induction (p := fun D _ => Fixes T D) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨x,y,rfl⟩
    exact h x y
  · intro x y
    simp
  · intro C D _ _ hc hd x y
    simp only [add_mul,mul_add,LinearMap.add_apply,map_add]
    rw [add_sub_add_comm,hc x y,hd x y]
    abel
  · intro c C _ hc x y
    simp only [LinearMap.smul_apply,map_smul,smul_mul_assoc,mul_smul_comm,← smul_sub,hc x y,smul_add]

theorem Fixes.bracket (h : Fixes R A) (x y : V) :
    A * R x y - R x y * A ∈ CurvatureTrace.span R := by
  rw [h x y]
  exact Submodule.add_mem _ (span_mem R _ _) (span_mem R _ _)

end Rigidity

end Paper
end AncientKRF
end
