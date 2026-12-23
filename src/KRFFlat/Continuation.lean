import KRFFlat.Atlas

/-! # The covering of values of a local system on a simply connected space. -/
noncomputable section
open Set Filter Function
open scoped Topology
namespace AncientKRF.Flat.Sheets

variable {M : Type*} [TopologicalSpace M] {T : Type*} {F : M → Type*}
  {π : T → M} (A : Sheets π F)

theorem covering : let _ := A.top; IsCoveringMap π := by
  let _ := A.top
  change IsCoveringMap π
  intro p
  let _ : TopologicalSpace (F p) := ⊥
  let _ : DiscreteTopology (F p) := ⟨rfl⟩
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := F p)
  let V := π ⁻¹' A.U p
  choose idx hi using fun z : V => A.covers p z z.2
  let f : V → A.U p := fun z => ⟨π z,z.2⟩
  have cf : Continuous f := (A.proj_cont.comp continuous_subtype_val).subtype_mk _
  have ci : Continuous idx := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hz : z.val ∈ A.sheet p (idx z) := ⟨π z, z.2, hi z⟩
    have h : ∀ᶠ w : V in 𝓝 z, w.val ∈ A.sheet p (idx z) :=
      continuousAt_subtype_val.eventually ((A.sheet_open p (idx z)).eventually_mem hz)
    refine (continuousAt_congr (g := fun _ => idx z) ?_).mpr continuousAt_const
    filter_upwards [h] with w hw
    exact A.unique p (π w) w.2 ((hi w).trans (A.sheet_value hw).2.symm)
  let g : A.U p × F p → V := fun a =>
    ⟨A.sec p a.2 a.1, by
      change π (A.sec p a.2 a.1) ∈ A.U p
      rw [A.proj p a.2 a.1 a.1.2]
      exact a.1.2⟩
  have cg : Continuous g := by
    apply Continuous.subtype_mk
    refine continuous_iff_continuousAt.mpr fun a => ?_
    have h : ∀ᶠ b : A.U p × F p in 𝓝 a, b.2 = a.2 :=
      continuousAt_snd.eventually ((isOpen_discrete ({a.2} : Set (F p))).eventually_mem rfl)
    have e : (fun b : A.U p × F p => A.sec p b.2 b.1) =ᶠ[𝓝 a]
        fun b => A.sec p a.2 b.1 := h.mono fun b hb => by simp only [hb]
    exact (continuousAt_congr e).mpr ((A.sec_cont p a.2).comp continuous_fst).continuousAt
  have left : LeftInverse g (fun z : V => (f z,idx z)) :=
    fun z => Subtype.ext (hi z)
  have right : RightInverse g (fun z : V => (f z,idx z)) := by
    intro a
    have h : π (g a).val = a.1.val := A.proj p a.2 a.1 a.1.2
    refine Prod.ext (Subtype.ext h) ?_
    apply A.unique p a.1.val a.1.2
    have z := hi (g a)
    rw [h] at z
    exact z
  let H : V ≃ₜ A.U p × F p :=
    { toFun := fun z => (f z, idx z)
      invFun := g
      left_inv := left
      right_inv := right
      continuous_toFun := cf.prodMk ci
      continuous_invFun := cg }
  exact ⟨inferInstance,A.U p,A.self p,A.op p,(A.op p).preimage A.proj_cont,H,fun _ => rfl⟩

include A in
theorem global [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    (p : M) (z : T) (hz : π z = p) :
    ∃ L : M → T, L p = z ∧ ∀ x : M, ∃ v : F x, L =ᶠ[𝓝 x] A.sec x v := by
  let _ := A.top
  have h : IsCoveringMap π := A.covering
  obtain ⟨L,hp,hL⟩ :=
    (h.existsUnique_continuousMap_lifts (ContinuousMap.id M) p z hz).exists
  have proj (y : M) : π (L y) = y := congrFun hL y
  refine ⟨L,hp,fun x => ?_⟩
  have hx : π (L x) ∈ A.U x := by rw [proj]; exact A.self x
  obtain ⟨v,hv⟩ := A.covers x (L x) hx
  have h' : L x ∈ A.sheet x v := ⟨π (L x),hx,hv⟩
  refine ⟨v,?_⟩
  filter_upwards [L.continuous.continuousAt.eventually ((A.sheet_open x v).eventually_mem h')]
    with y hy
  have ey := (A.sheet_value hy).2
  rw [proj] at ey
  exact ey.symm

end AncientKRF.Flat.Sheets
