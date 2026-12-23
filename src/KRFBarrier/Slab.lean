import KRFBarrier.System

/-! # Confinement and first contact on a buffered time slab. -/
noncomputable section
namespace AncientKRF.Harnack.TestSystem
open Set Filter
open scoped Topology

variable {M E : Type*} [TopologicalSpace M] [T2Space M] {T : M → Type*}
  [∀ x, AddCommGroup (T x)] [∀ x, Module ℝ (T x)]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {F : TestSystem T} {ρ : ℝ → M → ℝ} {ε L a b C : ℝ}

/-- Compactness and regularity data for an open interval at its left end.
Only the unperturbed coefficient bound uses the one-unit forward buffer. -/
structure Slab (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : TestSystem T) (ρ : ℝ → M → ℝ) (ε L a b C : ℝ) : Prop where
  hc : 0 ≤ C
  he : 0 < ε
  hl : 0 ≤ L
  lower : ∀ t > a, ∀ x, 1 ≤ ρ t x
  compact : ∀ c d : ℝ, a < c → IsCompact
    {p : ℝ × M | p.1 ∈ Icc c b ∧ ρ p.1 p.2 ≤ d}
  bounds : ∀ t ∈ Ioc a (b+1), ∀ x,
    TestBounds (F.D t x) (F.J x) (F.g t x) (t-a)⁻¹ C
  charts : ∀ p : ℝ × M, p.1 ∈ Ioc a b →
    ∃ e : ∀ x, E →ₗ[ℝ] T x, (∀ᶠ q in 𝓝 p, Function.Bijective (e q.2)) ∧
      ∀ y ∈ params E (2*level C ε/ε),
        ContinuousAt (fun z : (ℝ × M) × (E × E × ℝ) =>
          localTest (F.test ρ ε L a) F.g e z.1 z.2) (p,y)
  past : ∀ t ∈ Ioc a b, ∀ x w z, ContinuousWithinAt
    (fun s => F.test ρ ε L a s x w z) (Iio t) t

omit [T2Space M] in
theorem Slab.safe (s : Slab E F ρ ε L a b C)
    (p : ℝ × M) (ht : p.1 ∈ Ioc a b) (h : ¬Loss (F.test ρ ε L a) p) :
    ∀ᶠ q in 𝓝 p, ¬Loss (F.test ρ ε L a) q := by
  obtain ⟨e,hi,hf⟩ := s.charts p ht
  refine open_tests _ F.g e p h hi (Eventually.of_forall fun q => F.positive q.1 q.2)
    (Eventually.of_forall fun q => F.scale ρ ε L a q.1 q.2) ?_ hf
  have hev : ∀ᶠ q in 𝓝 p, q.1 ∈ Ioo a (b+1) :=
    continuous_fst.continuousAt.eventually (Ioo_mem_nhds ht.1 (by linarith [ht.2]))
  filter_upwards [hev] with q hq
  exact fun w z hw hz => (F.localization s.he s.hl s.lower s.bounds _ ⟨hq.1,hq.2.le⟩ _ w z hw hz).2.2

def FirstTouch (F : TestSystem T) (ρ : ℝ → M → ℝ) (ε L a t : ℝ) (x : M)
    (w z : T x) : Prop :=
  F.g t x w w = 1 ∧
  Touch (F.D t x) (F.J x) (F.g t x) (deltaFactor ε L a t * ρ t x) (psi ε L a t) w z ∧
  ∀ s ∈ Ioc a t, ∀ y u v, 0 ≤ F.test ρ ε L a s y u v

theorem Slab.first (s : Slab E F ρ ε L a b C)
    (fail : ∃ p : ℝ × M, p.1 ∈ Ioc a b ∧ Loss (F.test ρ ε L a) p) :
    ∃ t ∈ Ioc a b, ∃ x w z, F.FirstTouch ρ ε L a t x w z := by
  have h0 := div_pos s.he (level_pos s.hc s.he)
  have hK := s.compact (a+ε/level C ε) (level C ε/ε) (by linarith)
  let K : Set (ℝ × M) := {p | p.1 ∈ Icc (a+ε/level C ε) b ∧ ρ p.1 p.2 ≤ level C ε/ε}
  have htK (p) (h : p ∈ K) : p.1 ∈ Ioc a b :=
    ⟨lt_of_lt_of_le (lt_add_of_pos_right _ h0) h.1.1,h.1.2⟩
  have hloc (t) (ht : t ∈ Ioc a b) (x) (w z : T x)
      (hw : F.g t x w w = 1) (hz : F.test ρ ε L a t x w z ≤ 0) : (t,x) ∈ K := by
    have h := F.localization s.he s.hl s.lower s.bounds t
      ⟨ht.1,ht.2.trans (by linarith)⟩ x w z hw hz
    exact ⟨⟨by dsimp; linarith [h.1],ht.2⟩,h.2.1⟩
  obtain ⟨t,ht,x,w,z,hw,hz,hprev⟩ := first_unit a b (F.test ρ ε L a) F.g
    (fun t _ => F.positive t) (fun t _ => F.scale ρ ε L a t) hK htK hloc
    (fun p h => s.safe p (htK p h)) s.past fail
  exact ⟨t,ht,x,w,z,hw,⟨hprev t ⟨ht.1,le_rfl⟩ x,hz⟩,hprev⟩

end AncientKRF.Harnack.TestSystem
