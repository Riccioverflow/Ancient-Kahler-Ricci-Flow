import FullKRF.Rotate
import FullKRF.FrameExpansion

/-! # A local inverse for rotation and normal displacement -/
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

def Slice.chart (q : Slice e B R) (t : Operator V) : Operator V :=
  move (rotate (q.K t)) (R + q.N t)

theorem Slice.expansion (q : Slice e B R) : Expansion q.chart R id := by
  have h₁ := expansion_expEnd q.K
  have h₂ : Expansion (fun t => expEnd (-q.K t)) 1 (fun t => -q.K t) :=
    expansion_expEnd (-q.K)
  have h := h₁.transform_rule h₂ (expansion_affine R q.N)
  have hh : (fun t => deriv (q.K t) R + q.N t) = id := by
    funext t
    simp only [Slice.N_apply,add_sub_cancel,id_eq]
  rw [hh] at h
  exact h

theorem Slice.inverse (q : Slice e B R) :
    ∃ f : Operator V → Operator V, Tendsto f (𝓝 R) (𝓝 0) ∧
      ∀ᶠ S in 𝓝 R, q.chart (f S) = S := by
  let : CompleteSpace (Operator V) := op_complete V
  obtain ⟨h₀,L,hL,dL⟩ := q.expansion
  let d := ContinuousLinearEquiv.refl ℝ (Operator V)
  have he : L = d.toContinuousLinearMap := ContinuousLinearMap.ext dL
  rw [he] at hL
  have h₁ := hL.localInverse_tendsto
  have h₂ := hL.eventually_right_inverse
  rw [h₀] at h₁ h₂
  exact ⟨_,h₁,h₂⟩

end Rigidity

end Paper
end AncientKRF
end
