import FullKRF.FiniteCurvature
import FullKRF.AlignForms

/-! # A finite list of representatives with arbitrary orthonormal frames and varying scalar products -/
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

theorem finite_frames {α : Type*} [DecidableEq ι] (hc : c ≠ 0)
    (C : α → LinearMap.BilinForm ℝ V) (S : α → Operator V)
    (hb : ∀ i, LinearMap.IsSymm (C i)) (hp : ∀ i v, v ≠ 0 → 0 < C i v v)
    (he : ∀ i, ∃ f : Module.Basis ι ℝ V, ∀ j k, C i (f j) (f k) = if j = k then 1 else 0)
    (hs : ∀ i, SymmetricData (C i) (S i) c) :
    ∃ w : Finset α, ∀ i, ∃ j ∈ w, ∃ U : V ≃ₗ[ℝ] V,
      (∀ x y, C j (U x) (U y) = C i x y) ∧
      ∀ x y z, U (S i x y z) = S j (U x) (U y) (U z) := by
  classical
  cases isEmpty_or_nonempty α with
  | inl _ => exact ⟨∅,fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨a⟩ := h
    choose f hf using he
    choose U hu using fun i => align_forms (hf i) (hf a)
    let T i := move (U i) (S i)
    have ht (i : α) : SymmetricData (C a) (T i) c :=
      (hs i).change_inner (U i) (hu i)
    obtain ⟨w,hw⟩ := finite_curvature hc (hf a) (hb a) (hp a) T ht
    refine ⟨w,fun i => ?_⟩
    obtain ⟨j,hj,hij⟩ := hw i
    exact ⟨j,hj,frame_of_aligned (U i) (U j) (hu i) (hu j) hij⟩

end Rigidity

end Paper
end AncientKRF
end
