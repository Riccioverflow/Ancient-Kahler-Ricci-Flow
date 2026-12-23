import FullKRF.SimonsRicci

/-! # Vanishing of invariant Ricci-flat algebraic curvature by the adjoint trace inequality -/
noncomputable section
namespace AncientKRF.Paper.Simons
open Rigidity CurvatureTrace
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "EndV" => Module.End ℝ V
local notation "𝓡" => Rigidity.Operator V
variable {H : Submodule ℝ (Module.End ℝ V)}
    {R T : Rigidity.Operator V} {A B : Module.End ℝ V} {x y z w : V}
    {U : Submodule ℝ (Rigidity.Operator V)} {E : Submodule ℝ V}


variable [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ V] in
theorem Curvature.trace_ric (h : Curvature H R) (hs : System H)
    (e : OrthonormalBasis ι ℝ V) (x y : V) :
    LinearMap.trace ℝ V (ricEnd R x y) = ⟪ric e R x,y⟫ := by
  rw [trace_orthonormal (innerₗ V) e.toBasis (orthonormal_iff_ite.mp e.orthonormal),
    ric_apply,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ricEnd_apply _ h.alt]
  change ⟪e i,R (e i) x y⟫ = ⟪R x (e i) (e i),y⟫
  rw [hs.skew (h.mem x _),h.alt (e i) x,LinearMap.neg_apply,inner_neg_right]

theorem Curvature.zero_of_ric (h : Curvature H R) (hs : System H)
    (hi : Invariant R) {e : OrthonormalBasis ι ℝ V} (hz : ∀ v, ric e R v = 0) : R = 0 := by
  have he := orthonormal_iff_ite.mp e.orthonormal
  have hp : ∀ v : V, v ≠ 0 → 0 < innerₗ V v v := fun _ hv =>
    real_inner_self_pos.mpr hv
  have ha (x y : V) : Skew (innerₗ V) (R x y) := hs.skew (h.mem x y)
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have hle := action_bound (innerₗ V) R e.toBasis he hp ha h.alt hi h.cyclic x y
  rw [h.trace_ric hs e,h.trace_ric hs e,hz,hz,inner_zero_left,inner_zero_left,sub_zero] at hle
  apply e.toBasis.ext
  intro i
  change R x y (e i) = 0
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  apply le_antisymm _ real_inner_self_nonneg
  exact le_trans (Finset.single_le_sum (f := fun j => ⟪R x y (e j),R x y (e j)⟫)
    (fun j _ => real_inner_self_nonneg) (Finset.mem_univ i)) hle

end AncientKRF.Paper.Simons
end
