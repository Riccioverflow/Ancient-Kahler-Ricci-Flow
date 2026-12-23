import KRFRank.SublevelSeparation

/-! # A local test for the absence of distinct minima -/
noncomputable section
open Set Filter
open scoped Topology

namespace AncientKRF.Soliton

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x y : X} {a : ℝ}

def DescendingAt (f : X → ℝ) (x : X) : Prop :=
  ∃ z, f z < f x ∧ ∀ᶠ y in 𝓝 x, f y ≤ f x →
    y ∈ closure (connectedComponentIn {w | f w < f x} z)

def NoPass (f : X → ℝ) : Prop := ∀ x, IsLocalMin f x ∨ DescendingAt f x

variable [LocallyPathConnectedSpace X]

theorem NoPass.local_closure (hn : NoPass f) (hf : Continuous f)
    (hx : f x < a) (hy : y ∈ closure (connectedComponentIn {z | f z < a} x)) :
    ∀ᶠ w in 𝓝 y, f w ≤ a → w ∈ closure (connectedComponentIn {z | f z < a} x) := by
  let S := {z | f z < a}
  have hy' : f y ≤ a := closure_minimal (s := connectedComponentIn S x)
    ((connectedComponentIn_subset S x).trans fun w h => (show f w < a from h).le)
    (isClosed_le hf continuous_const) hy
  rcases hy'.lt_or_eq with he | he
  · have ho : IsOpen (connectedComponentIn S x) :=
      (isOpen_lt hf continuous_const).connectedComponentIn
    filter_upwards [ho.mem_nhds (closure_component (s := S) hx hy he)] with w hw
    exact fun _ => subset_closure hw
  rcases hn y with hm | ⟨z,hz,h⟩
  · obtain ⟨w,hw,hw'⟩ := mem_closure_iff_nhds.mp hy _ hm
    have ht : f w < a := connectedComponentIn_subset S x hw'
    exact (ht.not_ge (he ▸ (show f y ≤ f w from hw))).elim
  rw [he] at hz h
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff_nhds.mp hy _ h
  have ht : w ∈ S := connectedComponentIn_subset S x hw'
  have ht' : w ∈ connectedComponentIn S z := closure_component (s := S) hz (hw (le_of_lt (show f w < a from ht))) ht
  have hc : connectedComponentIn S x = connectedComponentIn S z :=
    (connectedComponentIn_eq hw').trans (connectedComponentIn_eq ht').symm
  change ∀ᶠ w in 𝓝 y, f w ≤ a → w ∈ closure (connectedComponentIn S x)
  rwa [hc]

variable [CompactSpace X] [T2Space X] [ConnectedSpace X]

omit [LocallyPathConnectedSpace X] [T2Space X] in
theorem reachable_nonempty (hf : Continuous f) (x y : X) : (reachable f x y).Nonempty := by
  obtain ⟨p,_,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
  refine ⟨f p + 1,isPreconnected_univ.subset_connectedComponentIn (mem_univ x) ?_ (mem_univ y)⟩
  exact fun z _ => (show f z ≤ f p from hm (mem_univ z)).trans_lt (lt_add_one (f p))

theorem NoPass.no_barrier (hn : NoPass f) (hf : Continuous f) (hy : f y ≤ f x) :
    sInf (reachable f x y) ≤ f x := by
  have hn' := reachable_nonempty hf x y
  have hb : BddBelow (reachable f x y) :=
    ⟨f y,fun t ht => le_of_lt (show f y < t from connectedComponentIn_subset _ x ht)⟩
  by_contra! h
  let a := sInf (reachable f x y)
  have hx : f x < a := h
  have hy' : y ∉ closure (connectedComponentIn {z | f z < a} x) := by
    intro hy'
    have he : a ∈ reachable f x y := closure_component (s := {z | f z < a}) hx hy' (hy.trans_lt hx)
    obtain ⟨r,hr,hr'⟩ := reachable_lower hf hx he
    exact hr'.not_ge (csInf_le hb hr)
  obtain ⟨r,hr,hr'⟩ := sublevel_separation hf isClosed_closure
    (subset_closure (mem_connectedComponentIn hx)) hy' (hy.trans hx.le)
    (fun _ hz => hn.local_closure hf hx hz)
  exact hr.not_ge (le_csInf hn' hr')

end AncientKRF.Soliton
end
