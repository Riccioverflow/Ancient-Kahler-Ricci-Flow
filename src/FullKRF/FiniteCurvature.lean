import FullKRF.CompactCurvature
import FullKRF.FrameSelection
import FullKRF.LocalRigidity

/-! # Finiteness of orthogonal curvature types at fixed nonzero Einstein constant -/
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

theorem finite_curvature [DecidableEq ι] (hc : c ≠ 0)
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hb : LinearMap.IsSymm B) (hp : ∀ v, v ≠ 0 → 0 < B v v)
    {α : Type*} (S : α → Operator V) (hs : ∀ i, SymmetricData B (S i) c) :
    ∃ w : Finset α, ∀ i, ∃ j ∈ w, FrameMatch B (S i) (S j) := by
  let U (R : Operator V) := {T | SymmetricData B T c → FrameMatch B R T}
  have hu : ∀ R ∈ {R : Operator V | SymmetricData B R c}, U R ∈ 𝓝 R := by
    intro R hr
    change SymmetricData B R c at hr
    obtain ⟨Q,_,_,hg,heq⟩ := hr.local_rigidity hc he hb hp
    exact heq.mono fun T h ht => FrameMatch.of_move (Q T) (hg T) (h ht)
  obtain ⟨t,_,ht⟩ := (compact_curvature he hp c).elim_nhds_subcover U hu
  apply frame_selection S t
  intro i
  obtain ⟨R,hr,hR⟩ := Set.mem_iUnion₂.mp (ht (show S i ∈ _ from hs i))
  exact ⟨R,hr,hR (hs i)⟩

end Rigidity

end Paper
end AncientKRF
end
