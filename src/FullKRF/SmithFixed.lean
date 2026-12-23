import FullKRF.SmithPoints
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Existence of fixed points and uniqueness of an isolated fixed point -/
noncomputable section
namespace AncientKRF.Paper.Smith
open Set Function
variable {X : Type*}
set_option maxHeartbeats 750000

open Filter Topology
variable [TopologicalSpace X] [T2Space X] [ContractibleSpace X] {T : X → X}
    {ι : Type*} [Fintype ι] {f : ι → X → ℝ}

theorem point_split (ht : Continuous T) (hi : Involutive T)
    (hc : ∀ i, Continuous (f i)) (he : ∀ x y, (∀ i, f i x = f i y) → x = y)
    {u : X → ZMod 2} {k : ZMod 2} (hu : ∀ x, u x + u (T x) = k)
    (hs : ∀ x, T x = x → Steady u x) {K : Set X} (hk : IsCompact K) :
    ∃ (a : ZMod 2) (b : X → ZMod 2), ∀ x ∈ K, u x = a + (b x + b (T x)) := by
  choose v hv hv' using fun i => choice_for ht hi (hc i)
  have hh : Split T (mark u) := by
    apply split_of_cover ht hi Finset.univ v hv
    · intro x
      rw [← d_transfer,mark_transfer,funext hu]
      exact mark_closed (a := fun _ => k) (.of_forall fun _ => rfl)
    · exact fun x hx => mark_closed (hs _ hx)
    intro x
    by_cases hx : T x = x
    · exact Or.inl (mark_closed (hs _ hx))
    have hh : ∃ i, f i x ≠ f i (T x) := by
      by_contra! hn
      exact hx (he x _ hn).symm
    obtain ⟨i,hi⟩ := hh
    exact Or.inr ⟨i,Finset.mem_univ _,hv' _ _ hi⟩
  obtain ⟨a,b,hab⟩ := hh _ hk
  refine ⟨a [],fun x => b [x],fun x hx => ?_⟩
  simpa only [mark,Pi.add_apply,d,add_zero,transfer_apply,List.map_cons,List.map_nil]
    using (hab x hx).point

theorem exists_fixed (ht : Continuous T) (hi : Involutive T)
    (hc : ∀ i, Continuous (f i)) (he : ∀ x y, (∀ i, f i x = f i y) → x = y) :
    ∃ p, T p = p := by
  by_contra! hn
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨u,hu⟩ := split_choice T hi
  obtain ⟨a,b,hb⟩ := point_split ht hi hc he (fun y => hu y (hn y))
    (fun y hy => False.elim (hn y hy)) (isCompact_singleton (x := T x) |>.insert x)
  have hx := hb x (by simp)
  have hx' := hb (T x) (by simp)
  rw [hi x,add_comm (b (T x)),← hx] at hx'
  have hh := hu x (hn x)
  rw [hx',twice] at hh
  exact zero_ne_one hh

theorem isolated_unique [RegularSpace X] (ht : Continuous T) (hi : Involutive T)
    (hc : ∀ i, Continuous (f i)) (he : ∀ x y, (∀ i, f i x = f i y) → x = y)
    {p q : X} (hp : T p = p) (hq : T q = q)
    (his : ∀ᶠ y in 𝓝 p, T y = y → y = p) : q = p := by
  classical
  obtain ⟨U,hU,ho,hu⟩ := exists_mem_nhds_isClosed_subset his
  let u := fun y => if y ∈ U ∧ T y ∈ U then (1 : ZMod 2) else 0
  have ha (y) : u y + u (T y) = 0 := by
    rw [show u (T y) = u y by simp only [u,hi y,and_comm],twice]
  have hs (y) (hy : T y = y) : Steady u y := by
    by_cases h : y = p
    · subst y
      have hU' : T ⁻¹' U ∈ 𝓝 p := ht.continuousAt.preimage_mem_nhds (hp.symm ▸ hU)
      filter_upwards [hU,hU'] with z hz hz'
      simp [u,hz,show T z ∈ U from hz',hp,mem_of_mem_nhds hU]
    have hn : y ∉ U := fun hh => h (hu hh hy)
    filter_upwards [ho.isOpen_compl.mem_nhds hn] with z hz
    simp [u,hn,show z ∉ U from hz]
  obtain ⟨a,b,hb⟩ := point_split ht hi hc he ha hs ((isCompact_singleton (x := q)).insert p)
  have hh := (hb p (by simp)).trans (show a + (b p + b (T p)) = u q by
    rw [hb q (by simp),hp,hq,twice,twice])
  have hx : q ∈ U := by
    by_contra hn
    simp [u,hp,mem_of_mem_nhds hU,hn] at hh
  exact hu hx hq

end AncientKRF.Paper.Smith
end
