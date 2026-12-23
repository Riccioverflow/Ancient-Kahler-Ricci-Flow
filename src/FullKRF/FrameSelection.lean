import FullKRF.FrameMatch

/-! # Selecting representatives from the given family rather than from its closure -/
noncomputable section
namespace AncientKRF
namespace Paper
open LinearMap CurvatureTrace
namespace Rigidity

set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    {B : LinearMap.BilinForm ℝ V} {A D : Module.End ℝ V}
    {R T : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V}


theorem frame_selection {α : Type*} (S : α → Operator V)
    (t : Finset (Operator V)) (ht : ∀ i, ∃ R ∈ t, FrameMatch B R (S i)) :
    ∃ w : Finset α, ∀ i, ∃ j ∈ w, FrameMatch B (S i) (S j) := by
  classical
  let I := {R : ↥t // ∃ i, FrameMatch B R.val (S i)}
  choose f hf using (fun R : I => R.property)
  refine ⟨Finset.univ.image f,?_⟩
  intro i
  obtain ⟨R,hr,hR⟩ := ht i
  let j : I := ⟨⟨R,hr⟩,i,hR⟩
  exact ⟨f j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,hR.symm.trans (hf j)⟩

end Rigidity

end Paper
end AncientKRF
end
