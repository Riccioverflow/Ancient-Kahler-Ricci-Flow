import FullKRF.NormalSphere
import FullKRF.NormalEquation

/-! # An Einstein symmetric curvature tensor is isolated in a normal slice -/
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

theorem SymmetricData.normal_isolated [DecidableEq ι] (h : SymmetricData B R c)
    (hc : c ≠ 0) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hb : LinearMap.IsSymm B) (hp : ∀ v, v ≠ 0 → 0 < B v v) :
    ∀ᶠ T : Operator V in 𝓝 0, SymmetricData B (R+T) c →
      (∀ X, Skew B X → innerForm e B T (deriv X R) = 0) → T = 0 := by
  have ht : Tendsto (fun T : Operator V => ‖T‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : Operator V))
  filter_upwards [ht.eventually (h.exclude_sphere hc he hb hp)] with T hT k ho
  by_contra hn
  let U := ‖T‖⁻¹ • T
  have hn' := norm_ne_zero_iff.mpr hn
  have hu : U ∈ Metric.sphere (0 : Operator V) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    simp only [U,norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ hn']
  have hu' : U ∈ directions e B R :=
    (directions e B R).smul_mem _ (h.difference e k ho)
  have hinv : Invariant (R + ‖T‖ • U) := by
    rw [show ‖T‖ • U = T from smul_inv_smul₀ hn' T]
    exact k.invariant
  exact hT U ⟨hu,hu'⟩ (secant_zero h.invariant hn' hinv)

end Rigidity

end Paper
end AncientKRF
end
