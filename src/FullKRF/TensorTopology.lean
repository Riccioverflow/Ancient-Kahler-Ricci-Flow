import FullKRF.OrbitMap
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # Operator norms for finite dimensional multilinear expressions in the rigidity argument -/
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

namespace TensorNorm

scoped instance mapGroup : NormedAddCommGroup (V →ₗ[ℝ] W) :=
  NormedAddCommGroup.induced (V →ₗ[ℝ] W) (V →L[ℝ] W) LinearMap.toContinuousLinearMap
    LinearMap.toContinuousLinearMap.injective

scoped instance mapSpace : NormedSpace ℝ (V →ₗ[ℝ] W) :=
  NormedSpace.induced ℝ (V →ₗ[ℝ] W) (V →L[ℝ] W) LinearMap.toContinuousLinearMap

end TensorNorm

open TensorNorm

theorem op_complete (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    CompleteSpace (Operator V) := FiniteDimensional.completeSpace ℝ _

theorem apply_tendsto [FiniteDimensional ℝ W] {α : Type*} {l : Filter α} {f : α → V →ₗ[ℝ] W} {g : V →ₗ[ℝ] W}
    {x : α → V} {y : V} (hf : Tendsto f l (𝓝 g)) (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => f i (x i)) l (𝓝 (g y)) := by
  have ht : Tendsto (fun i => (f i).toContinuousLinearMap) l (𝓝 g.toContinuousLinearMap) :=
    ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] W) ≃ₗ[ℝ] V →L[ℝ] W).toLinearMap.continuous_of_finiteDimensional.tendsto g).comp hf
  have hh : Continuous (fun z : (V →L[ℝ] W) × V => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hh.tendsto (_,y)).comp (ht.prodMk_nhds hx)

end Rigidity

end Paper
end AncientKRF
end
