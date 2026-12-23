import FullKRF.RotationIsometry

/-! # Orthogonal rotations from a linear family converge to the identity in both directions -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
open LinearMap CurvatureTrace
namespace Rigidity

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type*} [Fintype ι]
    {B : LinearMap.BilinForm ℝ V} {A D : Module.End ℝ V}
    {R T : Operator V} {e : Module.Basis ι ℝ V} {c : ℝ}

open TensorNorm

theorem expEnd_tendsto (K : Operator V →ₗ[ℝ] Module.End ℝ V) :
    Tendsto (fun T => expEnd (K T)) (𝓝 0) (𝓝 1) := by
  obtain ⟨h₀,_,h,_⟩ := expansion_expEnd K
  have ht := h.continuousAt.tendsto
  change expEnd (K 0) = 1 at h₀
  rw [h₀] at ht
  exact ht

theorem rotate_symm_preserves (ha : Skew B A) (x y : V) :
    B ((rotate A).symm x) ((rotate A).symm y) = B x y := by
  rw [← rotate_preserves ha,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

end Rigidity

end Paper
end AncientKRF
end
