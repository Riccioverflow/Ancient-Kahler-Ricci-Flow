import FullKRF.RicciGap
import FullKRF.SymmetricScaling

/-! # Compactness of the set of symmetric curvature tensors with fixed Einstein constant -/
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

theorem compact_curvature [DecidableEq ι] (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hp : ∀ v, v ≠ 0 → 0 < B v v) (c : ℝ) :
    IsCompact {R : Operator V | SymmetricData B R c} := by
  let : ProperSpace (Operator V) := FiniteDimensional.proper ℝ _
  have hl : Tendsto (fun t : ℝ => t⁻¹ * c) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.mul (tendsto_const_nhds (x := c)))
  obtain ⟨r,hr⟩ := eventually_atTop.1 (hl.eventually (ricci_gap he hp))
  have hc : IsClosed {R : Operator V | SymmetricData B R c} :=
    (symmetric_closed B).preimage
      (show Continuous (fun R : Operator V => (c, R)) from continuous_const.prodMk continuous_id)
  apply (isCompact_closedBall (0 : Operator V) (max r 0)).of_isClosed_subset hc
  intro T ht
  change SymmetricData B T c at ht
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! h
  have hn := (lt_of_le_of_lt (le_max_right r 0) h).ne'
  refine hr ‖T‖ ((le_max_left _ _).trans h.le) _ ?_ (ht.scale ‖T‖⁻¹)
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,
    inv_mul_cancel₀ hn]

end Rigidity

end Paper
end AncientKRF
end
