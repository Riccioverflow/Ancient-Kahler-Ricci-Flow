import KRFRank.Germs

/-! # Monodromy for germs with common neighborhoods of continuation -/
noncomputable section
open Set Filter
open scoped Topology

namespace AncientKRF.Continuation

variable {X Y : Type*} [TopologicalSpace X]
  {P : X → (X → Y) → Prop} {V W : Set X} {f g : X → Y} {x : X}



theorem System.cover (h : System P) : IsCoveringMap (State.base (P := P)) := by
  intro x
  obtain ⟨V,hx,ho,he,hu⟩ := h.extend x
  let I := {y : Y // ∃ f, P x f ∧ f x = y}
  obtain ⟨f,hf⟩ := h.exists_at x
  let : Nonempty I := ⟨⟨f x,f,hf,rfl⟩⟩
  let : Nonempty (X → State P) := ⟨fun _ => germ P x f hf⟩
  let : TopologicalSpace I := ⊥
  let : DiscreteTopology I := ⟨rfl⟩
  have full (i : I) : ∃ g, Branch P V g ∧ g x = i.val := by
    obtain ⟨u,hu',e⟩ := i.2
    obtain ⟨g,hg,hx'⟩ := he x hx u hu'
    exact ⟨g,hg,hx'.trans e⟩
  choose g hg gx using full
  have inj (i : I) : (sheet P V (g i)).InjOn State.base := by
    intro a ha b hb hab
    exact State.ext hab (ha.2.trans ((congrArg (g i) hab).trans hb.2.symm))
  have surj (i : I) : (sheet P V (g i)).SurjOn State.base V := fun y hy =>
    ⟨germ P y (g i) (hg i y hy),⟨hy,rfl⟩,rfl⟩
  have dis : Pairwise (fun i j => Disjoint (sheet P V (g i)) (sheet P V (g j))) := by
    intro i j hij
    rw [disjoint_left]
    intro a ha hb
    apply hij
    apply Subtype.ext
    exact (gx i).symm.trans ((hu _ _ (hg i) (hg j) _ ha.1
      (ha.2.symm.trans hb.2) hx).trans (gx j))
  have all : State.base ⁻¹' V ⊆ ⋃ i, sheet P V (g i) := by
    intro a ha
    obtain ⟨u,h'₁,h'₂⟩ := a.realized
    obtain ⟨v,hv,ev⟩ := he _ ha u h'₁
    let i : I := ⟨v x,v,hv x hx,rfl⟩
    refine mem_iUnion.mpr ⟨i,ha,?_⟩
    exact (ev.trans h'₂).symm.trans (hu v _ hv (hg i) x hx (gx i).symm ha)
  let T := IsOpen.trivializationDiscrete (f := State.base (P := P)) (fun i => sheet P V (g i))
    V ho (fun i {_} e => h.open_iff ho (hg i) e) inj surj dis all
  exact (IsEvenlyCovered.of_trivialization (t := T) (show x ∈ T.baseSet from hx)).to_isEvenlyCovered_preimage

theorem System.global [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (h : System P) (hf : P x f) :
    ∃ g : X → Y, g x = f x ∧ ∀ y, ∃ u, P y u ∧ g =ᶠ[𝓝 y] u := by
  obtain ⟨s,⟨hs,he⟩,_⟩ := h.cover.existsUnique_continuousMap_lifts (ContinuousMap.id X)
    x (germ P x f hf) rfl
  refine ⟨fun y => (s y).value,congrArg State.value hs,fun y => ?_⟩
  have eq (z) : (s z).base = z := congrFun he z
  obtain ⟨u,hu,hv⟩ := (s y).realized
  rw [eq] at hu hv
  obtain ⟨V,hV,hopen,hV'⟩ := mem_nhds_iff.mp (h.stable hu)
  have op := h.open_sheet hopen (show Branch P V u from fun _ hz => hV hz)
  have hy : s y ∈ sheet P V u := ⟨by rw [eq]; exact hV',by rw [eq]; exact hv.symm⟩
  refine ⟨u,hu,?_⟩
  filter_upwards [(op.preimage s.continuous).mem_nhds (show y ∈ s ⁻¹' sheet P V u from hy)]
    with z hz
  exact hz.2.trans (congrArg u (eq z))

end AncientKRF.Continuation
end
