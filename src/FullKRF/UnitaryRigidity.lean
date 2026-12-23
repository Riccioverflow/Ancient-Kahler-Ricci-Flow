import FullKRF.ComplexTransport
import FullKRF.ComplexNeighborhood
import FullKRF.LocalRigidity

/-! # Small orthogonal identifications intertwine curvature and the parallel complex structures exactly -/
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

theorem SymmetricData.unitary_rigidity [DecidableEq ι] (h : SymmetricData B R c)
    (hc : c ≠ 0) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hb : LinearMap.IsSymm B) (hp : ∀ v, v ≠ 0 → 0 < B v v) (ha : ParallelJ B R A)
    {α : Type*} {l : Filter α} {S : α → Operator V} {J : α → Module.End ℝ V}
    (hS : Tendsto S l (𝓝 R)) (hJ : Tendsto J l (𝓝 A)) :
    ∃ U : α → V ≃ₗ[ℝ] V,
      Tendsto (fun i => (U i).toLinearMap) l (𝓝 1) ∧
      Tendsto (fun i => (U i).symm.toLinearMap) l (𝓝 1) ∧
      (∀ i x y, B (U i x) (U i y) = B x y) ∧
      ∀ᶠ i in l, SymmetricData B (S i) c → ParallelJ B (S i) (J i) →
        (∀ x y z, U i (R x y z) = S i (U i x) (U i y) (U i z)) ∧
        ∀ x, U i (A x) = J i (U i x) := by
  obtain ⟨Q,hQ,hQ',hg,hm⟩ := h.local_rigidity hc he hb hp
  let U i := Q (S i)
  have ht : Tendsto (fun i => (U i).toLinearMap) l (𝓝 1) := hQ.comp hS
  have ht' : Tendsto (fun i => (U i).symm.toLinearMap) l (𝓝 1) := hQ'.comp hS
  refine ⟨U,ht,ht',fun i => hg (S i),?_⟩
  filter_upwards [hS.eventually hm,ha.sum_injective (conjugate_limit ht ht' A) hJ]
    with i hi hi' k hj
  have heq : move (U i) R = S i := hi k
  have hu : ParallelJ B (S i) ((U i).conj A) := by
    rw [← heq]
    exact ha.transport _ (hg (S i))
  have hh := k.parallelJ_eq hc e he hp hu hj hi'
  constructor
  · intro x y z
    rw [← heq,move_apply,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
  · intro x
    rw [← hh,conj_eval,LinearEquiv.symm_apply_apply]

end Rigidity

end Paper
end AncientKRF
end
