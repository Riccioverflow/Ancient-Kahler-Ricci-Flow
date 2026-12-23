import FullKRF.LiftPatch

/-! # Preferred lift endpoints on an exhaustion of a simply connected space -/
noncomputable section
open Function Set Filter
open scoped Topology unitInterval
namespace AncientKRF.Exhaustion
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {q : Z → Y} {f : ℕ → X → Y} {w : ℕ → X → Z} {a b c : X}

def OnCompacts (f : ℕ → X → Y) : Prop :=
  ∀ K, IsCompact K → ∀ᶠ i in atTop, ContinuousOn (f i) K

theorem push_trans {v : X → Y} (γ : Path a b) (δ : Path b c)
    (hg : ContinuousOn v (range γ)) (hd : ContinuousOn v (range δ))
    (ht : ContinuousOn v (range (γ.trans δ))) :
    (γ.trans δ).map' ht = (γ.map' hg).trans (δ.map' hd) := by
  ext t
  change v ((γ.trans δ) t) = _
  rw [Path.trans_apply,Path.trans_apply]
  split <;> rfl

theorem push_homotopy {v : X → Y} {γ δ : Path a b} (H : γ.Homotopy δ)
    (hh : ContinuousOn v (range H))
    (hg : ContinuousOn v (range γ)) (hd : ContinuousOn v (range δ)) :
    (γ.map' hg).Homotopic (δ.map' hd) := by
  refine ⟨{ toFun := v ∘ H
            continuous_toFun := hh.comp_continuous H.continuous (fun x => mem_range_self x)
            map_zero_left := fun t => congrArg v (H.apply_zero t)
            map_one_left := fun t => congrArg v (H.apply_one t)
            prop' := fun t x hx => congrArg v (H.prop t x hx) }⟩

variable [SimplyConnectedSpace X]

/-- For each fixed path the selected endpoints agree, eventually, with
monodromy along the mapped path. The threshold can depend on the path. -/
def Preferred (hq : IsCoveringMap q) (f : ℕ → X → Y) (a : X)
    (e : ∀ i, q ⁻¹' {f i a}) (w : ℕ → X → Z) : Prop :=
  ∀ (x : X) (γ : Path a x), ∀ᶠ i in atTop,
    ∃ hg : ContinuousOn (f i) (range γ),
      (hq.monodromy (.mk (γ.map' hg)) (e i) : Z) = w i x

theorem preferred_exists (hq : IsCoveringMap q) (hf : OnCompacts f)
    (e : ∀ i, q ⁻¹' {f i a}) : ∃ w, Preferred hq f a e w := by
  classical
  let γ := fun x => PathConnectedSpace.somePath a x
  let w := fun i x => if h : ContinuousOn (f i) (range (γ x)) then
      (hq.monodromy (.mk ((γ x).map' h)) (e i) : Z) else (e i : Z)
  refine ⟨w,fun x δ => ?_⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic δ (γ x)
  filter_upwards [hf _ (isCompact_range H.continuous),hf _ (isCompact_range (γ x).continuous),
    hf _ (isCompact_range δ.continuous)] with i hh hg hd
  refine ⟨hd,?_⟩
  rw [Path.Homotopic.Quotient.eq.mpr (push_homotopy H hh hd hg)]
  simp only [w,dite_eq_left hg]

end AncientKRF.Exhaustion
end
