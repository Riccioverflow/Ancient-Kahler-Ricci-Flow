import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # A leaf atlas from charts with smooth ambient extensions -/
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


structure LeafChart (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (i : N → M) (p : N) where
  chart : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))
  mem : p ∈ chart.source
  extend : M → (EuclideanSpace ℝ (Fin d))
  eq : (chart : N → (EuclideanSpace ℝ (Fin d))) = extend ∘ i
  forward : ∀ x ∈ chart.source, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,(EuclideanSpace ℝ (Fin d))) ∞ extend (i x)
  inverse : ∀ y ∈ chart.target, ContMDiffAt 𝓘(ℝ,(EuclideanSpace ℝ (Fin d))) 𝓘(ℝ,E) ∞ (i ∘ chart.symm) y

namespace LeafChart

variable (a : ∀ p, LeafChart k E i p)

@[instance_reducible] def atlasOf : ChartedSpace Vk N where
  atlas := Set.range (fun p => (a p).chart)
  chartAt := fun p => (a p).chart
  mem_chart_source := fun p => (a p).mem
  chart_mem_atlas := fun p => ⟨p,rfl⟩

theorem manifold : letI := atlasOf a; IsManifold 𝓘(ℝ,Vk) ∞ N := by
  let := atlasOf a
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  intro z hz
  let u := a p
  let v := a q
  have h₁ : z ∈ u.chart.target := hz.1.1
  have h₂ : u.chart.symm z ∈ v.chart.source := hz.1.2
  have hs := (v.forward _ h₂).comp z (u.inverse z h₁)
  have he : (fun x => v.chart (u.chart.symm x)) = v.extend ∘ i ∘ u.chart.symm :=
    funext fun x => congrFun v.eq (u.chart.symm x)
  rw [← he] at hs
  exact hs.contDiffAt.contDiffWithinAt

theorem inclusion : letI := atlasOf a; ContMDiff 𝓘(ℝ,Vk) I₁ ∞ i := by
  let := atlasOf a
  intro p
  rw [contMDiffAt_iff_source]
  exact ((a p).inverse _ ((a p).chart.map_source (a p).mem)).contMDiffWithinAt

theorem lift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {f : X → N}
    (hf : Continuous f) (hi : ContMDiff I I₁ ∞ (i ∘ f)) :
    letI := atlasOf a; ContMDiff I 𝓘(ℝ,Vk) ∞ f := by
  let := atlasOf a
  intro x
  refine contMDiffAt_iff_target.mpr ⟨hf.continuousAt,?_⟩
  let u := a (f x)
  change ContMDiffAt I 𝓘(ℝ,Vk) ∞ (u.chart ∘ f) x
  rw [u.eq,Function.comp_assoc]
  exact (u.forward _ u.mem).comp x (hi x)

end LeafChart
end AncientKRF.Rectangles
end
