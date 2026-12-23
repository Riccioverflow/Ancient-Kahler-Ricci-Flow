import FullKRF.TensorTopology
import FullKRF.ComplexCentralizer

/-! # Uniqueness of a nearby compatible complex structure once curvature has been aligned -/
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

theorem conjugate_limit {U : α → V ≃ₗ[ℝ] V}
    (hU : Tendsto (fun i => (U i).toLinearMap) l (𝓝 1))
    (hD : Tendsto (fun i => (U i).symm.toLinearMap) l (𝓝 1))
    (A : Module.End ℝ V) :
    Tendsto (fun i => (U i).conj A) l (𝓝 A) := by
  let L : Module.End ℝ V →ₗ[ℝ] Module.End ℝ (Module.End ℝ V) := LinearMap.llcomp ℝ V V V
  have hk := (L.continuous_of_finiteDimensional.tendsto 1).comp hU
  have hh := ((L A).continuous_of_finiteDimensional.tendsto 1).comp hD
  exact apply_tendsto hk hh

omit [FiniteDimensional ℝ V] in
theorem ParallelJ.double_injective (h : ParallelJ B R A) :
    Function.Injective (A + A) := by
  intro x y he
  have he' : A x = A y := by
    rw [LinearMap.add_apply,LinearMap.add_apply,← two_smul ℝ,← two_smul ℝ] at he
    exact smul_right_injective V (two_ne_zero : (2 : ℝ) ≠ 0) he
  have hx (v : V) : A (A v) = -v := DFunLike.congr_fun h.square v
  exact neg_injective ((hx x).symm.trans ((congrArg A he').trans (hx y)))

theorem ParallelJ.sum_injective (h : ParallelJ B R A) {f g : α → Module.End ℝ V}
    (hf : Tendsto f l (𝓝 A)) (hg : Tendsto g l (𝓝 A)) :
    ∀ᶠ i in l, Function.Injective (f i + g i) := by
  let D : Module.End ℝ V →ₗ[ℝ] (V →L[ℝ] V) := LinearMap.toContinuousLinearMap.toLinearMap
  have ht := (D.continuous_of_finiteDimensional.tendsto _).comp (hf.add hg)
  have he : {L : V →L[ℝ] V | Function.Injective L} ∈ 𝓝 (D (A+A)) :=
    ContinuousLinearMap.isOpen_injective.mem_nhds h.double_injective
  exact ht he

end Rigidity

end Paper
end AncientKRF
end
