import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Separation.Regular

/-! # Lifting maps defined on increasing compact sets
The maps and the selected points over them need not be continuous off
the compact set under consideration.
-/
noncomputable section
open Function Set Filter
open scoped Topology
namespace AncientKRF.Exhaustion
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {q : Z → Y} {f : ℕ → X → Y} {w : ℕ → X → Z}

def LiftsOn (q : Z → Y) (f : ℕ → X → Y) (w : ℕ → X → Z) (U : Set X) (g : ℕ → X → Z) : Prop :=
  (∀ᶠ i in atTop, ContinuousOn (g i) U ∧ EqOn (q ∘ g i) (f i) U) ∧
  ∀ x ∈ U, ∀ᶠ i in atTop, g i x = w i x

def Patch (q : Z → Y) (f : ℕ → X → Y) (w : ℕ → X → Z) (s : Set X) : Prop :=
  IsCompact (closure s) ∧ ∃ U, IsOpen U ∧ closure s ⊆ U ∧ ∃ g, LiftsOn q f w U g

variable [LocallyConnectedSpace X] {s t U V : Set X} {g h : ℕ → X → Z}

theorem agreement (hq : IsCoveringMap q) (hu : IsOpen U) (hv : IsOpen V)
    (hg : LiftsOn q f w U g) (hh : LiftsOn q f w V h) (hc : IsCompact s)
    (hs : s ⊆ U ∩ V) : ∀ᶠ i in atTop, EqOn (g i) (h i) s := by
  refine hc.induction_on (p := fun A => ∀ᶠ i in atTop, EqOn (g i) (h i) A)
    (Eventually.of_forall fun _ => eqOn_empty _ _) ?_ ?_ ?_
  · intro A B hAB hB
    exact hB.mono fun _ he => he.mono hAB
  · intro A B hA hB
    filter_upwards [hA,hB] with i hi hj using hi.union hj
  · intro x hx
    obtain ⟨T,hT,ho,hxT,hconn⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : LocallyConnectedSpace X) x _ ((hu.inter hv).mem_nhds (hs hx))
    refine ⟨T,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxT),?_⟩
    have htu := hT.trans inter_subset_left
    have htv := hT.trans inter_subset_right
    filter_upwards [hg.1,hh.1,hg.2 x (hs hx).1,hh.2 x (hs hx).2] with i hi hj hix hjx
    exact hq.eqOn_of_comp_eqOn hconn.isPreconnected (hi.1.mono htu) (hj.1.mono htv)
      ((hi.2.mono htu).trans (hj.2.mono htv).symm) hxT (hix.trans hjx.symm)

variable [T2Space X] [LocallyCompactSpace X]

theorem Patch.union (hq : IsCoveringMap q) (hs : Patch q f w s) (ht : Patch q f w t) :
    Patch q f w (s ∪ t) := by
  classical
  obtain ⟨hs,U,hu,hsu,g,hg⟩ := hs
  obtain ⟨ht,V,hv,htv,h,hh⟩ := ht
  obtain ⟨A,hA,hsa,hau⟩ := exists_compact_between hs hu hsu
  obtain ⟨B,hB,htb,hbv⟩ := exists_compact_between ht hv htv
  have ha : interior A ⊆ U := interior_subset.trans hau
  have hb : interior B ⊆ V := interior_subset.trans hbv
  let r := fun i x => if x ∈ interior A then g i x else h i x
  rw [Patch,closure_union]
  refine ⟨hs.union ht,interior A ∪ interior B,isOpen_interior.union isOpen_interior,
    union_subset_union hsa htb,r,?_,?_⟩
  · filter_upwards [hg.1,hh.1,agreement hq hu hv hg hh (hA.inter hB)
      (inter_subset_inter hau hbv)] with i hi hj he
    have hra : EqOn (r i) (g i) (interior A) := fun x hx => ite_eq_left hx
    have hrb : EqOn (r i) (h i) (interior B) := by
      intro x hx
      unfold r
      split
      · rename_i hy
        exact he ⟨interior_subset hy,interior_subset hx⟩
      · rfl
    refine ⟨((hi.1.mono ha).congr hra).union_of_isOpen ((hj.1.mono hb).congr hrb)
      isOpen_interior isOpen_interior,?_⟩
    rintro x (hx|hx)
    · exact (congrArg q (hra hx)).trans (hi.2 (ha hx))
    · exact (congrArg q (hrb hx)).trans (hj.2 (hb hx))
  · intro x hx
    by_cases hxA : x ∈ interior A
    · simpa only [r,ite_eq_left hxA] using hg.2 x (ha hxA)
    · simpa only [r,ite_eq_right hxA] using hh.2 x (hb (hx.resolve_left hxA))

theorem lift_compact_of_local (hq : IsCoveringMap q) (hc : IsCompact s)
    (hl : ∀ x : X, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ g, LiftsOn q f w U g) :
    ∀ᶠ i in atTop, ∃ r : X → Z, ContinuousOn r s ∧ EqOn (q ∘ r) (f i) s := by
  have he : Patch q f w s := by
    refine hc.induction_on (p := Patch q f w) ?_ ?_ (fun _ _ => Patch.union hq) ?_
    · refine ⟨by simp,∅,isOpen_empty,by simp,w,?_,by simp⟩
      exact Eventually.of_forall fun _ => ⟨continuousOn_empty _,eqOn_empty _ _⟩
    · rintro A B hab ⟨hb,V,hv,hbv,g,hg⟩
      exact ⟨hb.of_isClosed_subset isClosed_closure (closure_mono hab),
        V,hv,(closure_mono hab).trans hbv,g,hg⟩
    · intro x _
      obtain ⟨U,hu,hx,g,hg⟩ := hl x
      obtain ⟨W,ho,hxW,hWU,hW⟩ := exists_open_between_and_isCompact_closure
        isCompact_singleton hu (singleton_subset_iff.mpr hx)
      exact ⟨W,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (hxW (mem_singleton x))),hW,U,hu,hWU,g,hg⟩
  obtain ⟨_,U,_,hs,g,hg⟩ := he
  filter_upwards [hg.1] with i hi using
    ⟨g i,hi.1.mono (subset_closure.trans hs),hi.2.mono (subset_closure.trans hs)⟩

end AncientKRF.Exhaustion
end
