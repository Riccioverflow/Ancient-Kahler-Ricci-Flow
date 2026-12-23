import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LocalExtr

/-! # Separation of two points below the lowest common sublevel -/
noncomputable section
open Set Filter
open scoped Topology

namespace AncientKRF.Soliton

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x y : X} {a : ℝ}

def reachable (f : X → ℝ) (x y : X) : Set ℝ :=
  {r | y ∈ connectedComponentIn {z | f z < r} x}

theorem closure_component {s : Set X} (hx : x ∈ s)
    (hy : y ∈ closure (connectedComponentIn s x)) (hy' : y ∈ s) :
    y ∈ connectedComponentIn s x := by
  let C := connectedComponentIn s x
  have hc : IsPreconnected (insert y C) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hy subset_closure)
  exact hc.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hx))
    (insert_subset hy' (connectedComponentIn_subset _ _)) (mem_insert _ _)

theorem reachable_lower [LocallyPathConnectedSpace X] (hf : Continuous f) (hx : f x < a)
    (hy : a ∈ reachable f x y) : ∃ r ∈ reachable f x y, r < a := by
  let s := {z | f z < a}
  let C := connectedComponentIn s x
  have hc : IsOpen C := (isOpen_lt hf continuous_const).connectedComponentIn
  have hx' : x ∈ C := mem_connectedComponentIn hx
  have hpath : IsPathConnected C := hc.isConnected_iff_isPathConnected.mp
    ⟨⟨x,hx'⟩,isPreconnected_connectedComponentIn⟩
  obtain ⟨γ,hγ⟩ := hpath.joinedIn x hx' y hy
  obtain ⟨t,_,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (hf.comp γ.continuous).continuousOn
  have ht : f (γ t) < a := connectedComponentIn_subset s x (hγ t)
  obtain ⟨r,hr,hr'⟩ := exists_between ht
  refine ⟨r,?_,hr'⟩
  have hs : range γ ⊆ {z | f z < r} := by
    rintro _ ⟨u,rfl⟩
    exact (hm (mem_univ u)).trans_lt hr
  exact (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0,γ.source⟩
    hs ⟨1,γ.target⟩

variable [CompactSpace X] [T2Space X]

theorem sublevel_separation (hf : Continuous f) {C : Set X} (hC : IsClosed C)
    (hx : x ∈ C) (hy : y ∉ C) (hy' : f y ≤ a)
    (ho : ∀ z ∈ C, ∀ᶠ w in 𝓝 z, f w ≤ a → w ∈ C) :
    ∃ r > a, ∀ t ∈ reachable f x y, r ≤ t := by
  let B := {w | f w ≤ a} \ C
  have hB : IsClosed B := by
    apply isClosed_of_closure_subset
    intro z hz
    have hfa : f z ≤ a := closure_minimal (s := B) sdiff_subset
      (isClosed_le hf continuous_const) hz
    refine ⟨hfa,fun h => ?_⟩
    obtain ⟨w,hw,hw'⟩ := mem_closure_iff_nhds.mp hz _ (ho z h)
    exact hw'.2 (hw hw'.1)
  obtain ⟨U,V,hu,hv,hU,hV,hd⟩ := normal_separation hC hB
    (disjoint_left.mpr (fun _ h h' => h'.2 h))
  have hc : ∃ r > a, {w | f w < r} ⊆ U ∪ V := by
    by_cases h : (U ∪ V)ᶜ.Nonempty
    · obtain ⟨p,hp,hm⟩ := (hu.union hv).isClosed_compl.isCompact.exists_isMinOn h hf.continuousOn
      have ha : a < f p := by
        refine lt_of_not_ge fun hle => hp ?_
        by_cases hp' : p ∈ C
        · exact .inl (hU hp')
        exact .inr (hV ⟨hle,hp'⟩)
      exact ⟨f p,ha,fun w hw => Classical.byContradiction fun hn => (not_lt_of_ge (show f p ≤ f w from hm (show w ∈ (U ∪ V)ᶜ from hn))) (show f w < f p from hw)⟩
    exact ⟨a+1,lt_add_one _,fun w _ => Classical.byContradiction fun hn => h ⟨w,hn⟩⟩
  obtain ⟨r,hr,hs⟩ := hc
  refine ⟨r,hr,fun t ht => le_of_not_gt fun h => ?_⟩
  have hx' : f x < t := by
    by_contra hn
    have hh : y ∈ connectedComponentIn {z | f z < t} x := ht
    rw [connectedComponentIn_eq_empty (show x ∉ {z | f z < t} from hn)] at hh
    exact hh
  have hsub : connectedComponentIn {z | f z < t} x ⊆ U ∪ V :=
    (connectedComponentIn_subset _ _).trans fun w hw => hs (lt_trans hw h)
  have h₁ := isPreconnected_connectedComponentIn.subset_left_of_subset_union hu hv hd hsub
    ⟨x,mem_connectedComponentIn hx',hU hx⟩
  exact disjoint_left.mp hd (h₁ ht) (hV ⟨hy',hy⟩)

end AncientKRF.Soliton
end
