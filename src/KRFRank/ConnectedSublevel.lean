import KRFRank.GlobalMinimum

/-! # No mountain pass implies connected closed sublevel sets -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF.Soliton

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x y : X} {a : ℝ}
    [LocallyPathConnectedSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

theorem NoPass.no_separation (hn : NoPass f) (hf : Continuous f)
    {U V : Set X} (hU : IsClosed U) (hV : IsClosed V)
    (hc : {z | f z ≤ a} ⊆ U ∪ V) (hd : Disjoint U V)
    (hx : f x ≤ a) (hx' : x ∈ U) (hy : f y ≤ f x) (hy' : y ∈ V) : False := by
  let C := {z | f z ≤ a} ∩ U
  have hC : IsClosed C := (isClosed_le hf continuous_const).inter hU
  have ho (z : X) (hz : z ∈ C) : ∀ᶠ w in 𝓝 z, f w ≤ a → w ∈ C := by
    have h : z ∈ Vᶜ := fun h => disjoint_left.mp hd hz.2 h
    filter_upwards [hV.isOpen_compl.mem_nhds h] with w hw
    exact fun hw' => ⟨hw',(hc hw').resolve_right hw⟩
  obtain ⟨r,hr,hl⟩ := sublevel_separation hf hC (x := x) ⟨hx,hx'⟩
    (show y ∉ C from fun h => disjoint_left.mp hd h.2 hy') (hy.trans hx) ho
  exact hr.not_ge ((le_csInf (reachable_nonempty hf x y) hl).trans
    ((hn.no_barrier hf hy).trans hx))

theorem NoPass.sublevel (hn : NoPass f) (hf : Continuous f) (a : ℝ) :
    IsPreconnected {z | f z ≤ a} := by
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_le hf continuous_const)]
  intro U V hU hV hc hd
  by_cases hu : {z | f z ≤ a} ⊆ U
  · exact .inl hu
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hu
  have hyv := (hc hy).resolve_left hy'
  right
  intro x hx
  by_contra hx'
  have hxu := (hc hx).resolve_right hx'
  rcases le_total (f y) (f x) with h|h
  · exact hn.no_separation hf hU hV hc hd hx hxu h hyv
  exact hn.no_separation hf hV hU (by rw [union_comm]; exact hc) hd.symm hy hyv h hxu

end AncientKRF.Soliton
end
