import FullKRF.CommonComplex
import FullKRF.ParallelSign
import FullKRF.FiniteFrames

/-! # Finitely many unitary curvature types of irreducible Hermitian symmetric Einstein factors -/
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

universe u

theorem finite_unitary {α : Type u} [DecidableEq ι] (hc : c ≠ 0)
    (C : α → LinearMap.BilinForm ℝ V) (S : α → Operator V) (K : α → Module.End ℝ V)
    (hb : ∀ i, LinearMap.IsSymm (C i)) (hp : ∀ i v, v ≠ 0 → 0 < C i v v)
    (he : ∀ i, ∃ f : Module.Basis ι ℝ V, ∀ j k, C i (f j) (f k) = if j = k then 1 else 0)
    (hs : ∀ i, SymmetricData (C i) (S i) c) (hk : ∀ i, ParallelJ (C i) (S i) (K i))
    (hir : ∀ i, Simple (S i)) :
    ∃ (I : Type u) (_ : Finite I) (σ : α → I),
      ∀ i j, σ i = σ j → ComplexFrame (C i) (C j) (S i) (S j) (K i) (K j) := by
  classical
  obtain ⟨w,hw⟩ := finite_frames hc C S hb hp he hs
  let H := ↥w × Bool
  let A (a : H) := C a.1.val
  let T (a : H) := S a.1.val
  let J (a : H) : Module.End ℝ V := if a.2 then K a.1.val else -K a.1.val
  have h (i : α) : ∃ a : H, ∃ U : V ≃ₗ[ℝ] V,
      (∀ x y, A a (U x) (U y) = C i x y) ∧
      (∀ x y z, U (S i x y z) = T a (U x) (U y) (U z)) ∧ U.conj (K i) = J a := by
    obtain ⟨j,hj,U,hU,hR⟩ := hw i
    obtain ⟨b,hb'⟩ := he j
    rcases (hk i).conjugate_sign (hk j) (hs j) hc b hb' (hp j) (hir j) U hU hR with h₁|h₂
    · exact ⟨(⟨j,hj⟩,true),U,hU,hR,h₁⟩
    · exact ⟨(⟨j,hj⟩,false),U,hU,hR,h₂⟩
  choose σ U hU hR hK using h
  refine ⟨H,inferInstance,σ,fun i j hij => ?_⟩
  have hi := hU i
  have hr := hR i
  have hj := hK i
  rw [hij] at hi hr hj
  exact common_complex (U i) (U j) hi (hU j) hr (hR j) (hj.trans (hK j).symm)

end Rigidity

end Paper
end AncientKRF
end
