import FullKRF.SymmetricClosed
import FullKRF.RicciFlatTensor

/-! # A uniform gap between the Einstein constant and zero on the curvature unit sphere -/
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

theorem ricci_gap [DecidableEq ι] (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hp : ∀ v, v ≠ 0 → 0 < B v v) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ T ∈ Metric.sphere (0 : Operator V) 1, ¬ SymmetricData B T a := by
  let : ProperSpace (Operator V) := FiniteDimensional.proper ℝ _
  apply (isCompact_sphere (0 : Operator V) 1).eventually_forall_of_forall_eventually
  intro T hT
  apply (symmetric_closed B).isOpen_compl.mem_nhds
  intro h
  change SymmetricData B T 0 at h
  have hz := h.toAlgebraic.zero_of_ricci h.invariant e he hp (fun x y =>
    (h.ricci x y).trans (zero_mul _))
  simp [hz] at hT

end Rigidity

end Paper
end AncientKRF
end
