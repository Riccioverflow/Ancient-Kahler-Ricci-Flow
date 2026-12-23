import FullKRF.TensorTopology

/-! # Continuous tensor contraction and infinitesimal action -/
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
variable {α : Type*} {l : Filter α}
    {f : α → Operator V} {g : α → Module.End ℝ V}

theorem slot_tendsto (hf : Tendsto f l (𝓝 T)) (x y : V) :
    Tendsto (fun i => f i x y) l (𝓝 (T x y)) :=
  apply_tendsto (apply_tendsto hf tendsto_const_nhds) tendsto_const_nhds

theorem deriv_tendsto (hg : Tendsto g l (𝓝 A)) (hf : Tendsto f l (𝓝 T)) :
    Tendsto (fun i => deriv (g i) (f i)) l (𝓝 (deriv A T)) := by
  have hh := ((actionMap V).continuous_of_finiteDimensional.tendsto A).comp hg
  simpa only [Function.comp_def,actionMap_apply] using apply_tendsto hh hf

def remainderAt (R T : Operator V) (u : ℝ) (x y : V) : Operator V :=
  deriv (R x y) T + deriv (T x y) R + u • deriv (T x y) T

theorem remainder_tendsto {a : α → ℝ} (ha : Tendsto a l (𝓝 0)) (hf : Tendsto f l (𝓝 T))
    (R : Operator V) (x y : V) :
    Tendsto (fun i => remainderAt R (f i) (a i) x y) l
      (𝓝 (deriv (R x y) T + deriv (T x y) R)) := by
  have h₀ := slot_tendsto hf x y
  have h₁ := deriv_tendsto (A := R x y) tendsto_const_nhds hf
  have h₂ := deriv_tendsto (T := R) h₀ tendsto_const_nhds
  simpa only [remainderAt, zero_smul, add_zero] using
    (h₁.add h₂).add (ha.smul (deriv_tendsto h₀ hf))

end Rigidity

end Paper
end AncientKRF
end
