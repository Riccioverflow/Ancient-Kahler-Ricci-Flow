import KRFBarrier.Homogeneous
import KRFBarrier.Weights

/-! # First constrained contact on a noncompact space.
Local representatives are sufficient. They may use different frames at different points. -/
noncomputable section
namespace AncientKRF.Harnack
open Set Filter
open scoped Topology

variable {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y]

theorem local_positive {p : P} {L : Set Y} (hL : IsCompact L)
    {f : P → Y → ℝ} (hf : ∀ y ∈ L, ContinuousAt (fun z : P × Y => f z.1 z.2) (p,y))
    (pos : ∀ y ∈ L, 0 < f p y) :
    ∀ᶠ q in 𝓝 p, ∀ y ∈ L, 0 < f q y := by
  exact hL.eventually_forall_of_forall_eventually
    (fun y hy => (hf y hy).eventually (lt_mem_nhds (pos y hy)))

theorem good_near {p : P} {L : Set Y} (hL : IsCompact L)
    (bad : P → Prop) (no : ¬bad p) (f : P → Y → ℝ)
    (hf : ∀ y ∈ L, ContinuousAt (fun z : P × Y => f z.1 z.2) (p,y))
    (atp : ∀ y ∈ L, f p y ≤ 0 → bad p)
    (rep : ∀ᶠ q in 𝓝 p, bad q → ∃ y ∈ L, f q y ≤ 0) :
    ∀ᶠ q in 𝓝 p, ¬bad q := by
  have pos := local_positive hL hf (fun y hy => lt_of_not_ge fun h => no (atp y hy h))
  filter_upwards [pos,rep] with q hq hrep
  intro hbad
  obtain ⟨y,hy,hneg⟩ := hrep hbad
  exact (hq y hy).not_ge hneg

theorem compact_bad [T2Space P] (bad : P → Prop) {K : Set P} (hK : IsCompact K)
    (good : ∀ p ∈ K, ¬bad p → ∀ᶠ q in 𝓝 p, ¬bad q) :
    IsCompact (K ∩ {p | bad p}) := by
  apply hK.of_isClosed_subset _ inter_subset_left
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  by_cases hpK : p ∈ K
  · filter_upwards [good p hpK (fun h => hp ⟨hpK,h⟩)] with q hq
    exact fun h => hq h.2
  · filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hpK] with q hq
    exact fun h => hq h.1

variable {M : Type*} [TopologicalSpace M] [T2Space M]

theorem first_bad (a b : ℝ) (bad strict : ℝ × M → Prop)
    {K : Set (ℝ × M)} (hK : IsCompact K) (time : ∀ p ∈ K, p.1 ∈ Ioc a b)
    (loc : ∀ p : ℝ × M, p.1 ∈ Ioc a b → bad p → p ∈ K)
    (good : ∀ p ∈ K, ¬bad p → ∀ᶠ q in 𝓝 p, ¬bad q)
    (past : ∀ t ∈ Ioc a b, ∀ x, strict (t,x) → ∀ᶠ s in 𝓝[<] t, bad (s,x))
    (fail : ∃ p : ℝ × M, p.1 ∈ Ioc a b ∧ bad p) :
    ∃ t ∈ Ioc a b, ∃ x, bad (t,x) ∧
      ∀ s ∈ Ioc a t, ∀ y, ¬strict (s,y) := by
  obtain ⟨p,hp,hbad⟩ := fail
  obtain ⟨⟨t,x⟩,⟨ht,hx⟩,hm⟩ := (compact_bad bad hK good).exists_isMinOn
    ⟨p,loc p hp hbad,hbad⟩ continuous_fst.continuousOn
  have htime : t ∈ Ioc a b := time (t,x) ht
  refine ⟨t,htime,x,hx,?_⟩
  rintro s ⟨has,hst⟩ y hsy
  have ev := past s ⟨has,hst.trans htime.2⟩ y hsy
  have hne : ∀ᶠ u in 𝓝[<] s, u < s := self_mem_nhdsWithin
  have hgt : ∀ᶠ u in 𝓝[<] s, a < u := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds has)
  obtain ⟨u,hu,hus,hat⟩ := (ev.and (hne.and hgt)).exists
  have hut : u < t := lt_of_lt_of_le hus hst
  have huK := loc (u,y) ⟨hat,hut.le.trans htime.2⟩ hu
  exact hut.not_ge (hm (show (u,y) ∈ K ∩ {q | bad q} from ⟨huK,hu⟩))

end AncientKRF.Harnack
