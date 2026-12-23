import KRFBarrier.First

/-! # First contact in a family of cones with moving unit spheres. -/
noncomputable section
namespace AncientKRF.Harnack
open Set Filter
open scoped Topology

variable {M : Type*} {T : M → Type*} [∀ x, AddCommGroup (T x)] [∀ x, Module ℝ (T x)]

def Loss (f : ℝ → ∀ x, T x → T x → ℝ) (p : ℝ × M) : Prop :=
  ∃ w v : T p.2, w ≠ 0 ∧ f p.1 p.2 w v ≤ 0

def Negative (f : ℝ → ∀ x, T x → T x → ℝ) (p : ℝ × M) : Prop :=
  ∃ w v : T p.2, w ≠ 0 ∧ f p.1 p.2 w v < 0

theorem Loss.unit {f : ℝ → ∀ x, T x → T x → ℝ} {t : ℝ} {x : M}
    (a : Loss f (t,x)) (g : Form (T x)) (pd : ∀ w, w ≠ 0 → 0 < g w w)
    (sc : ∀ (r : ℝ) (w z : T x), f t x (r • w) z = r^2 * f t x w z) :
    ∃ w z, g w w = 1 ∧ f t x w z ≤ 0 := by
  obtain ⟨w,z,hw,hz⟩ := a
  let r := (Real.sqrt (g w w))⁻¹
  have q := pd w hw
  refine ⟨r • w,z,?_,?_⟩
  · simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    rw [← mul_assoc,← pow_two]
    unfold r
    rw [inv_pow,Real.sq_sqrt q.le,inv_mul_cancel₀ q.ne']
  · rw [sc]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hz

variable [TopologicalSpace M] [T2Space M]

theorem first_unit (a b : ℝ) (f : ℝ → ∀ x, T x → T x → ℝ)
    (g : ℝ → ∀ x, Form (T x))
    (pd : ∀ t ∈ Ioc a b, ∀ x w, w ≠ 0 → 0 < g t x w w)
    (sc : ∀ t ∈ Ioc a b, ∀ x (r : ℝ) (w z : T x), f t x (r • w) z = r^2 * f t x w z)
    {K : Set (ℝ × M)} (hK : IsCompact K) (time : ∀ p ∈ K, p.1 ∈ Ioc a b)
    (loc : ∀ t ∈ Ioc a b, ∀ x w z, g t x w w = 1 → f t x w z ≤ 0 → (t,x) ∈ K)
    (good : ∀ p ∈ K, ¬Loss f p → ∀ᶠ q in 𝓝 p, ¬Loss f q)
    (past : ∀ t ∈ Ioc a b, ∀ x w z, ContinuousWithinAt (fun s => f s x w z) (Iio t) t)
    (fail : ∃ p : ℝ × M, p.1 ∈ Ioc a b ∧ Loss f p) :
    ∃ t ∈ Ioc a b, ∃ x w z, g t x w w = 1 ∧ f t x w z = 0 ∧
      ∀ s ∈ Ioc a t, ∀ y u v, 0 ≤ f s y u v := by
  have compact : ∀ p : ℝ × M, p.1 ∈ Ioc a b → Loss f p → p ∈ K := by
    rintro ⟨t,x⟩ ht h
    obtain ⟨w,z,hw,hz⟩ := h.unit _ (pd t ht x) (sc t ht x)
    exact loc t ht x w z hw hz
  have earlier (t) (ht : t ∈ Ioc a b) (x) (h : Negative f (t,x)) :
      ∀ᶠ s in 𝓝[<] t, Loss f (s,x) := by
    obtain ⟨w,z,hw,hz⟩ := h
    filter_upwards [(past t ht x w z).eventually (gt_mem_nhds hz)] with s hs
    exact ⟨w,z,hw,le_of_lt hs⟩
  obtain ⟨t,ht,x,hx,hprev⟩ := first_bad a b (Loss f) (Negative f) hK time compact good earlier fail
  obtain ⟨w,z,hw,hz⟩ := hx.unit _ (pd t ht x) (sc t ht x)
  have hn (s) (hs : s ∈ Ioc a t) (y) (u v : T y) : 0 ≤ f s y u v := by
    by_cases hu : u = 0
    · have h0 := sc s ⟨hs.1,hs.2.trans ht.2⟩ y 0 u v
      simpa [hu] using (le_of_eq h0.symm)
    · exact le_of_not_gt fun h => hprev s hs y ⟨u,v,hu,h⟩
  exact ⟨t,ht,x,w,z,hw,le_antisymm hz (hn t ⟨ht.1,le_rfl⟩ x w z),hn⟩

end AncientKRF.Harnack
