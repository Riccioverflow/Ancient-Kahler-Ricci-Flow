import KRFRank.Monodromy
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # A continuous square root of a nonzero rank-one positive kernel -/
noncomputable section
open Set Filter
open scoped Topology

namespace AncientKRF.Continuation

variable {X Y : Type*} [TopologicalSpace X] {K : X → Y → Y → ℝ}
  {x : X} {i : Y} {f g : Y → ℝ}

def Root (K : X → Y → Y → ℝ) (x : X) (f : Y → ℝ) : Prop :=
  ∀ i j, K x i j = f i * f j

structure RankOne (K : X → Y → Y → ℝ) : Prop where
  cont : ∀ i j, Continuous (fun x => K x i j)
  pos : ∀ x, ∃ i, 0 < K x i i
  factor : ∀ x, ∃ f, Root K x f

def RootNear (K : X → Y → Y → ℝ) (x : X) (f : X → Y → ℝ) : Prop :=
  ∀ᶠ z in 𝓝 x, Root K z (f z) ∧ ∀ i, ContinuousAt (fun y => f y i) z

def localRoot (K : X → Y → Y → ℝ) (i : Y) (x : X) (j : Y) : ℝ :=
  K x i j / Real.sqrt (K x i i)

omit [TopologicalSpace X] in
theorem Root.neg (hf : Root K x f) : Root K x (-f) := fun i j => by simp [hf i j]

omit [TopologicalSpace X] in
theorem Root.ext_pos (hf : Root K x f) (hg : Root K x g)
    (hp : 0 < f i * g i) : f = g := by
  have he := (hf i i).symm.trans (hg i i)
  have hi : f i = g i := by
    rcases mul_self_eq_mul_self_iff.mp he with h|h
    · exact h
    rw [h,neg_mul] at hp
    exact (not_lt_of_ge (neg_nonpos.mpr (mul_self_nonneg _)) hp).elim
  have hn : f i ≠ 0 := left_ne_zero_of_mul hp.ne'
  funext j
  apply mul_left_cancel₀ hn
  rw [← hf i j,hi,← hg i j]

omit [TopologicalSpace X] in
theorem Root.sign (hf : Root K x f) (hg : Root K x g)
    (hp : 0 < K x i i) : f = g ∨ f = -g := by
  have hf' : f i ≠ 0 := left_ne_zero_of_mul (hp.trans_eq (hf i i)).ne'
  have hg' : g i ≠ 0 := left_ne_zero_of_mul (hp.trans_eq (hg i i)).ne'
  rcases lt_or_gt_of_ne (mul_ne_zero hf' hg') with hl|hr
  · exact Or.inr (hf.ext_pos hg.neg (i := i) (by simpa using hl))
  exact Or.inl (hf.ext_pos hg hr)

theorem RankOne.local_near (h : RankOne K) (hi : 0 < K x i i) :
    RootNear K x (localRoot K i) := by
  filter_upwards [(h.cont i i).continuousAt.eventually (lt_mem_nhds hi)] with z hz
  change 0 < K z i i at hz
  refine ⟨?_,fun j => (h.cont i j).continuousAt.div (h.cont i i).continuousAt.sqrt
    (Real.sqrt_pos.mpr hz).ne'⟩
  intro j k
  unfold localRoot
  rw [div_mul_div_comm,Real.mul_self_sqrt hz.le]
  apply (eq_div_iff hz.ne').mpr
  obtain ⟨q,hq⟩ := h.factor z
  rw [hq,hq,hq,hq]
  ac_rfl

variable {s : Set X}

theorem RankOne.system [LocallyPathConnectedSpace X] (h : RankOne K) : System (RootNear K) := by
  constructor
  · intro x
    obtain ⟨i,hi⟩ := h.pos x
    exact ⟨_,h.local_near hi⟩
  · intro x f hf
    exact eventually_eventually_nhds.mpr hf
  · intro x f g hf hg he
    obtain ⟨i,hi⟩ := h.pos x
    have hp : 0 < f x i * g x i := by
      rw [← he,← hf.self_of_nhds.1 i i]
      exact hi
    have hc := (hf.self_of_nhds.2 i).mul (hg.self_of_nhds.2 i)
    filter_upwards [hf,hg,hc.eventually (lt_mem_nhds hp)] with y h₁ h₂ hy
    exact h₁.1.ext_pos h₂.1 (i := i) hy
  intro x
  obtain ⟨i,hi⟩ := h.pos x
  obtain ⟨V,⟨ho,hx,hV⟩,hu⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp
    ((h.cont i i).continuousAt.preimage_mem_nhds (lt_mem_nhds hi))
  have hv (z) (hz : z ∈ V) : 0 < K z i i := hu hz
  have hl (z) (hz : z ∈ V) := h.local_near (hv z hz)
  refine ⟨V,hx,ho,?_,?_⟩
  · intro y hy f hf
    rcases hf.self_of_nhds.1.sign (hl y hy).self_of_nhds.1 (hv y hy) with h₁|h₂
    · exact ⟨_,hl,h₁.symm⟩
    refine ⟨fun z => -localRoot K i z,fun z hz => ?_,h₂.symm⟩
    filter_upwards [hl z hz] with w hw
    exact ⟨hw.1.neg,fun j => (hw.2 j).neg⟩
  intro f g hf hg y hy he z hz
  let p := fun t => f t i * g t i
  have hp : ContinuousOn p V := fun t ht =>
    (((hf t ht).self_of_nhds.2 i).mul ((hg t ht).self_of_nhds.2 i)).continuousWithinAt
  have hy' : 0 < p y := by
    unfold p
    rw [← he,← (hf y hy).self_of_nhds.1 i i]
    exact hv y hy
  apply (hf z hz).self_of_nhds.1.ext_pos (hg z hz).self_of_nhds.1 (i := i)
  by_contra! hle
  obtain ⟨w,hw,hw'⟩ := hV.isConnected.isPreconnected.intermediate_value hz hy hp
    (show 0 ∈ Icc (p z) (p y) from ⟨hle,hy'.le⟩)
  have h₁ := (hv w hw).trans_eq ((hf w hw).self_of_nhds.1 i i)
  have h₂ := (hv w hw).trans_eq ((hg w hw).self_of_nhds.1 i i)
  exact mul_ne_zero (left_ne_zero_of_mul h₁.ne') (left_ne_zero_of_mul h₂.ne') hw'

theorem RankOne.global_root [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (h : RankOne K) (x : X) :
    ∃ f : X → Y → ℝ, (∀ i, Continuous (fun y => f y i)) ∧ ∀ y, Root K y (f y) := by
  obtain ⟨g,hg⟩ := h.system.exists_at x
  obtain ⟨f,_,hf⟩ := h.system.global hg
  refine ⟨f,fun i => continuous_iff_continuousAt.mpr fun y => ?_,fun y => ?_⟩
  · obtain ⟨u,hu,he⟩ := hf y
    exact (hu.self_of_nhds.2 i).congr (he.symm.mono fun z hz => congrFun hz i)
  obtain ⟨u,hu,he⟩ := hf y
  rw [he.eq_of_nhds]
  exact hu.self_of_nhds.1

end AncientKRF.Continuation
end
