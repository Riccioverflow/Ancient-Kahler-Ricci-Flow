import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Regular

/-! # Compact images of locally parametrized fibers in any target space -/
namespace AncientKRF.TwoPlanes
open Set Filter
open scoped Topology

theorem compact_parametric_range {P E Y : Type*} [TopologicalSpace Y] [TopologicalSpace P] [T2Space P] [CompactSpace P]
    [TopologicalSpace E] {K : Set E} (hK : IsCompact K) (A : P → Set Y)
    (h : ∀ p : P, ∃ f : P × E → Y, ∀ᶠ q in 𝓝 p,
      A q = (fun y => f (q,y)) '' K ∧ ∀ y ∈ K, ContinuousAt f (q,y)) :
    IsCompact (⋃ p, A p) := by
  let S (U : Set P) := ⋃ q ∈ U, A q
  have sub {U V : Set P} (hu : U ⊆ V) : S U ⊆ S V :=
    iUnion_mono fun q => iUnion_mono' fun hq => ⟨hu hq,Subset.rfl⟩
  have aux : ∃ B, IsCompact B ∧ S univ ⊆ B ∧ B ⊆ S univ := by
    refine isCompact_univ.induction_on
      (p := fun U => ∃ B, IsCompact B ∧ S U ⊆ B ∧ B ⊆ S univ)
      ⟨∅,isCompact_empty,by simp [S],empty_subset _⟩ ?_ ?_ ?_
    · rintro U V hv ⟨B,hb,hle,hb'⟩
      exact ⟨B,hb,(sub hv).trans hle,hb'⟩
    · rintro U V ⟨B,hb,he,hb'⟩ ⟨C,hc,hf,hc'⟩
      refine ⟨B ∪ C,hb.union hc,?_,union_subset hb' hc'⟩
      exact iUnion₂_subset fun q hq => hq.elim
        (fun hu => (subset_iUnion₂ (s := fun i (_ : i ∈ U) => A i) q hu).trans (he.trans subset_union_left))
        (fun hv => (subset_iUnion₂ (s := fun i (_ : i ∈ V) => A i) q hv).trans (hf.trans subset_union_right))
    intro p _
    obtain ⟨f,hf⟩ := h p
    obtain ⟨W,hw,ho,hp⟩ := mem_nhds_iff.mp hf
    obtain ⟨U,hu,hm,hs⟩ := exists_compact_subset ho hp
    have he : S U = f '' (U ×ˢ K) := by
      ext y
      constructor
      · intro hy
        obtain ⟨q,hq,h⟩ := mem_iUnion₂.mp hy
        rw [(hw (hs hq)).1] at h
        obtain ⟨z,hz,rfl⟩ := h
        exact ⟨(q,z),⟨hq,hz⟩,rfl⟩
      rintro ⟨⟨q,z⟩,⟨hq,hz⟩,rfl⟩
      apply mem_iUnion₂.mpr
      refine ⟨q,hq,?_⟩
      rw [(hw (hs hq)).1]
      exact ⟨z,hz,rfl⟩
    refine ⟨U,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hm),
      S U,?_,Subset.rfl,sub (subset_univ _)⟩
    rw [he]
    exact (hu.prod hK).image_of_continuousOn fun z hz =>
      ((hw (hs hz.1)).2 z.2 hz.2).continuousWithinAt
  obtain ⟨B,hB,hs,hs'⟩ := aux
  simpa only [Set.Subset.antisymm hs' hs,S,iUnion_true,mem_univ] using hB

end AncientKRF.TwoPlanes
