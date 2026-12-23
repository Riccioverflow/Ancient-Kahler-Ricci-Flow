import FullKRF.NormalProjection
import FullKRF.OrbitMap

/-! # Linear separation of the change of frame from the transverse component -/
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


structure Slice (e : Module.Basis ι ℝ V) (B : LinearMap.BilinForm ℝ V) (R : Operator V) where
  K : Operator V →ₗ[ℝ] Module.End ℝ V
  skew : ∀ S, Skew B (K S)
  orth : ∀ S X, Skew B X → innerForm e B (S - deriv (K S) R) (deriv X R) = 0

theorem slice_exists [FiniteDimensional ℝ V] (e : Module.Basis ι ℝ V)
    (hp : ∀ v, v ≠ 0 → 0 < B v v) (R : Operator V) : Nonempty (Slice e B R) := by
  obtain ⟨L,hL⟩ := normal_projection (innerForm_pos e hp) (orbitMap B R)
  refine ⟨⟨(generators B).subtype.comp L,fun S => (L S).property,?_⟩⟩
  intro S X hX
  have h := hL S ⟨X,hX⟩
  rw [orbitMap_apply,orbitMap_apply] at h
  exact h

variable {e : Module.Basis ι ℝ V}

def Slice.N (q : Slice e B R) : Module.End ℝ (Operator V) :=
  LinearMap.id - ((actionMap V).flip R).comp q.K

theorem Slice.N_apply (q : Slice e B R) (S : Operator V) :
    q.N S = S - deriv (q.K S) R := by
  change S - actionMap V (q.K S) R = _
  rw [actionMap_apply]

end Rigidity

end Paper
end AncientKRF
end
