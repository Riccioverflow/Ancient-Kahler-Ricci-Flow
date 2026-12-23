import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Compactness.SigmaCompact

/-! # A Borel set of representatives inside a prescribed open set -/
open Set MeasureTheory
open scoped Topology
namespace AncientKRF.Cover

/-- Choose one sheet per image point, without choosing a global fundamental domain. -/
theorem representatives {X Y : Type*} [TopologicalSpace X] [SigmaCompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsLocalHomeomorph π) (U : Set X) (hU : IsOpen U) :
    ∃ A : Set X, MeasurableSet A ∧ A ⊆ U ∧ InjOn π A ∧ π '' A = π '' U := by
  classical
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let V (x : X) := (hπ.localInverseAt x).target
  have ho (x) : IsOpen (V x) := (hπ.localInverseAt x).open_target
  have hn (x) : V x ∈ 𝓝 x := (ho x).mem_nhds hπ.self_mem_localInverseAt_target
  obtain ⟨D,hD,hcov⟩ := countable_cover_nhds_of_sigmaCompact hn
  have hmem (x : X) : ∃ y ∈ D, x ∈ V y := by
    have hx : x ∈ ⋃ y ∈ D, V y := by rw [hcov]; exact mem_univ _
    obtain ⟨y,hy,hx'⟩ := mem_iUnion₂.mp hx
    exact ⟨y,hy,hx'⟩
  obtain ⟨z,hz,_⟩ := hmem (Classical.arbitrary X)
  obtain ⟨a,ha⟩ := hD.exists_eq_range ⟨z,hz⟩
  let W (i : ℕ) := U ∩ V (a i)
  let L (i : ℕ) := π '' W i
  have hw (i) : IsOpen (W i) := hU.inter (ho _)
  have hl (i) : MeasurableSet (L i) := (hπ.isOpenMap _ (hw i)).measurableSet
  let A := ⋃ i : ℕ, W i ∩ π ⁻¹' disjointed L i
  have hsub : A ⊆ U := iUnion_subset fun _ => inter_subset_left.trans inter_subset_left
  refine ⟨A,MeasurableSet.iUnion (fun i => (hw i).measurableSet.inter
    ((MeasurableSet.disjointed hl i).preimage hπ.continuous.measurable)),hsub,?_,
    Subset.antisymm (image_mono hsub) ?_⟩
  · intro x hx y hy he
    obtain ⟨i,hx₁,hx₂⟩ := mem_iUnion.mp hx
    obtain ⟨j,hy₁,hy₂⟩ := mem_iUnion.mp hy
    have hij : i = j := by
      by_contra h
      exact disjoint_left.mp (disjoint_disjointed L h) hx₂
        (show π x ∈ disjointed L j from he.symm ▸ (show π y ∈ disjointed L j from hy₂))
    subst j
    exact hπ.injOn_localInverseAt_target (x := a i) hx₁.2 hy₁.2 he
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hxy⟩ := hmem x
    rw [ha] at hy
    obtain ⟨i,rfl⟩ := hy
    have hix : π x ∈ ⋃ j, disjointed L j := by
      rw [iUnion_disjointed]
      exact mem_iUnion.mpr ⟨i,x,⟨hx,hxy⟩,rfl⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hix
    obtain ⟨w,hw',he⟩ := disjointed_subset L j hj
    exact ⟨w,mem_iUnion.mpr ⟨j,hw',show π w ∈ disjointed L j from he.symm ▸ hj⟩,he⟩

end AncientKRF.Cover
