import FullKRF.NormalIsolation
import FullKRF.SmallRotation
import FullKRF.SliceCoordinates

/-! # Local orthogonal rigidity for normalized nonzero Einstein symmetric curvature -/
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

theorem SymmetricData.local_rigidity [DecidableEq ι] (h : SymmetricData B R c)
    (hc : c ≠ 0) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hb : LinearMap.IsSymm B) (hp : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ U : Operator V → V ≃ₗ[ℝ] V,
      Tendsto (fun S => (U S).toLinearMap) (𝓝 R) (𝓝 1) ∧
      Tendsto (fun S => (U S).symm.toLinearMap) (𝓝 R) (𝓝 1) ∧
      (∀ S x y, B (U S x) (U S y) = B x y) ∧
      ∀ᶠ S in 𝓝 R, SymmetricData B S c → move (U S) R = S := by
  obtain ⟨q⟩ := slice_exists e hp R
  obtain ⟨f,hf,heq⟩ := q.inverse
  refine ⟨fun S => rotate (q.K (f S)),(expEnd_tendsto q.K).comp hf,
    (expEnd_tendsto (-q.K)).comp hf,fun S => rotate_preserves (q.skew (f S)),?_⟩
  have hN : Tendsto (fun S => q.N (f S)) (𝓝 R) (𝓝 0) := by
    have ht := (q.N.continuous_of_finiteDimensional.tendsto 0).comp hf
    rw [map_zero] at ht
    exact ht
  filter_upwards [heq,hN.eventually (h.normal_isolated hc he hb hp)] with S hs h₀ k
  let A := q.K (f S)
  change move (rotate A) (R + q.N (f S)) = S at hs
  have hk := k.transport (rotate A).symm (rotate_symm_preserves (q.skew (f S)))
  rw [← hs,move_back] at hk
  have hz : q.N (f S) = 0 := by
    apply h₀ hk
    rw [Slice.N_apply]
    exact q.orth _
  rw [hz,add_zero] at hs
  exact hs

end Rigidity

end Paper
end AncientKRF
end
