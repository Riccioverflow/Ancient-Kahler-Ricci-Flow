import FullKRF.LiftPath

/-! # Lifts on simply connected neighborhoods -/

noncomputable section
open Function Set Filter
open scoped Topology unitInterval
namespace AncientKRF.Exhaustion
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {q : Z → Y} {f : ℕ → X → Y} {w : ℕ → X → Z} {a b c : X}

theorem lift_on_open {v : X → Y} {U : Set X} {x : X}
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    (hq : IsCoveringMap q) (hv : ContinuousOn v U) (hx : x ∈ U) {z : Z} (hz : q z = v x) :
    ∃ r : X → Z, ContinuousOn r U ∧ EqOn (q ∘ r) v U ∧ r x = z := by
  classical
  obtain ⟨g,⟨hg,he⟩,_⟩ := hq.existsUnique_continuousMap_lifts
    ⟨U.domRestrict v,continuousOn_iff_continuous_domRestrict.mp hv⟩ (⟨x,hx⟩ : U) z hz
  let r := fun y => if hy : y ∈ U then g ⟨y,hy⟩ else z
  have hr (y : X) (hy : y ∈ U) : r y = g ⟨y,hy⟩ := by simp only [r,dite_eq_left hy]
  refine ⟨r,?_,?_,(hr x hx).trans hg⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : U.domRestrict r = g := funext fun y => hr y y.2
    rw [heq]
    exact g.continuous
  · intro y hy
    exact (congrArg q (hr y hy)).trans (congrFun he ⟨y,hy⟩)

theorem Preferred.local_lift {hq : IsCoveringMap q} {e : ∀ i, q ⁻¹' {f i a}}
    (hw : Preferred hq f a e w) (hf : OnCompacts f) {U : Set X} {x : X}
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] [PathConnectedSpace X]
    (hx : x ∈ U) (hc : IsCompact (closure U)) :
    ∃ g, LiftsOn q f w U g := by
  classical
  let γ := PathConnectedSpace.somePath a x
  let ok := fun i (r : X → Z) =>
    ContinuousOn r U ∧ EqOn (q ∘ r) (f i) U ∧ r x = w i x
  have hgood : ∀ᶠ i in atTop, ∃ r, ok i r := by
    filter_upwards [hf _ hc,hw x γ] with i hi he
    obtain ⟨h,he⟩ := he
    apply lift_on_open hq (hi.mono subset_closure) hx
    rw [← he]
    exact (hq.monodromy (.mk (γ.map' h)) (e i)).property
  let g := fun i => if h : ∃ r, ok i r then h.choose else w i
  have hg : ∀ᶠ i in atTop, ok i (g i) := by
    filter_upwards [hgood] with i hi
    simp only [g,dite_eq_left hi]
    exact hi.choose_spec
  refine ⟨g,hg.mono (fun _ h => ⟨h.1,h.2.1⟩),?_⟩
  intro y hy
  let δ₀ := PathConnectedSpace.somePath (⟨x,hx⟩ : U) (⟨y,hy⟩ : U)
  let δ : Path x y := δ₀.map continuous_subtype_val
  have hd : range δ ⊆ U := by
    rintro _ ⟨t,rfl⟩
    exact (δ₀ t).2
  filter_upwards [hg,hw x γ,hw y (γ.trans δ),hf _ (isCompact_range δ.continuous)]
    with i hi hj hk hiδ
  obtain ⟨hiγ,hex⟩ := hj
  obtain ⟨hit,hey⟩ := hk
  rw [push_trans γ δ hiγ hiδ hit,Path.Homotopic.Quotient.mk_trans,
    hq.monodromy_trans_apply] at hey
  let Γ : C(I,Z) := ⟨g i ∘ δ,hi.1.comp_continuous δ.continuous (fun t => hd (mem_range_self t))⟩
  have hl : q ∘ Γ = (δ.map' hiδ : I → Y) :=
    funext fun t => hi.2.1 (hd (mem_range_self t))
  have hz : Γ 0 = (hq.monodromy (.mk (γ.map' hiγ)) (e i) : Z) := by
    change g i (δ 0) = _
    rw [δ.source,hi.2.2,hex]
  have ht := hq.monodromy_eq_apply_one (γ := δ.map' hiδ) (Γ := Γ) hl
    (e := hq.monodromy (.mk (γ.map' hiγ)) (e i)) hz
  rw [ht] at hey
  change g i (δ 1) = _ at hey
  rwa [δ.target] at hey

end AncientKRF.Exhaustion
end
