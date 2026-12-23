import FullKRF.NormalDirections
import FullKRF.OrbitLimit

/-! # Limits of normalized symmetric tensors with varying Einstein constant -/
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

theorem symmetric_limit {α : Type*} {l : Filter α} [l.NeBot]
    {S : α → Operator V} {b : α → ℝ}
    (hS : Tendsto S l (𝓝 R)) (hb : Tendsto b l (𝓝 c))
    (hs : ∀ᶠ i in l, SymmetricData B (S i) (b i)) : SymmetricData B R c := by
  have hs' := slot_tendsto hS
  have ht (x y z : V) := apply_tendsto (hs' x y) (tendsto_const_nhds (x := z))
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro x y
    exact (generators B).isClosed_of_finiteDimensional.mem_of_tendsto (hs' x y)
      (hs.mono fun _ h => h.skew x y)
  · intro x y
    exact tendsto_nhds_unique_of_eventuallyEq (hs' x y) (hs' y x).neg
      (hs.mono fun _ h => h.alt x y)
  · intro x y z
    exact tendsto_nhds_unique_of_eventuallyEq (((ht x y z).add (ht y z x)).add (ht z x y))
      tendsto_const_nhds (hs.mono fun _ h => h.bianchi x y z)
  · intro x y
    apply deriv_zero_iff.mp
    exact tendsto_nhds_unique_of_eventuallyEq (deriv_tendsto (hs' x y) hS) tendsto_const_nhds
      (hs.mono fun _ h => deriv_zero_iff.mpr (h.invariant x y))
  · intro x y
    exact tendsto_nhds_unique_of_eventuallyEq
      (((ric x y).continuous_of_finiteDimensional.tendsto R).comp hS)
      (hb.mul tendsto_const_nhds) (hs.mono fun _ h => h.ricci x y)

theorem symmetric_closed (B : LinearMap.BilinForm ℝ V) :
    IsClosed {z : ℝ × Operator V | SymmetricData B z.2 z.1} := by
  rw [isClosed_iff_forall_filter]
  intro z l _ hs h
  exact symmetric_limit ((continuous_snd.tendsto z).mono_left h)
    ((continuous_fst.tendsto z).mono_left h) (le_principal_iff.mp hs)

end Rigidity

end Paper
end AncientKRF
end
