import KRFRank.SurfaceChart

/-! # Restricting two locally inverse maps to a chart -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff

namespace AncientKRF.Rectangles
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type*} [TopologicalSpace N] {i : N → M}
local notation "I₁" => 𝓘(ℝ,E)
variable {k : ℕ}
local notation "Vk" => EuclideanSpace ℝ (Fin k)


theorem LeafChart.exists_of_inverse (hi : Continuous i) {p : N}
    (f : M → Vk) (g : Vk → N)
    (hf : ∀ᶠ x in 𝓝 p, ContMDiffAt I₁ 𝓘(ℝ,Vk) ∞ f (i x) ∧ g (f (i x)) = x)
    (hg : ∀ᶠ y in 𝓝 (f (i p)), ContinuousAt g y ∧
      ContMDiffAt 𝓘(ℝ,Vk) I₁ ∞ (i ∘ g) y ∧ f (i (g y)) = y) :
    Nonempty (LeafChart k E i p) := by
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp hf
  obtain ⟨V,hV,hv,hq⟩ := mem_nhds_iff.mp hg
  have hc : ContinuousOn (f ∘ i) U := fun x hx =>
    ((hU hx).1.continuousAt.comp hi.continuousAt).continuousWithinAt
  have hd : ContinuousOn g V := fun y hy => (hV hy).1.continuousWithinAt
  let e : OpenPartialHomeomorph N Vk :=
    { toFun := f ∘ i
      invFun := g
      source := U ∩ (f ∘ i) ⁻¹' V
      target := V ∩ g ⁻¹' U
      map_source' := fun x hx => ⟨hx.2,show g (f (i x)) ∈ U by rw [(hU hx.1).2]; exact hx.1⟩
      map_target' := fun y hy => ⟨hy.2,show f (i (g y)) ∈ V by rw [(hV hy.1).2.2]; exact hy.1⟩
      left_inv' := fun _ hx => (hU hx.1).2
      right_inv' := fun _ hy => (hV hy.1).2.2
      open_source := hc.isOpen_inter_preimage ho hv
      open_target := hd.isOpen_inter_preimage hv ho
      continuousOn_toFun := hc.mono inter_subset_left
      continuousOn_invFun := hd.mono inter_subset_left }
  exact ⟨⟨e,⟨hp,hq⟩,f,rfl,fun _ hx => (hU hx.1).1,fun _ hy => (hV hy.1).2.1⟩⟩

end AncientKRF.Rectangles
end
