import KRFBarrier.Directions

/-! # Positivity is open in spacetime for bounded nonpositive tests. -/
noncomputable section
namespace AncientKRF.Harnack
open Set Filter Metric
open scoped Topology

variable {M E : Type*} [TopologicalSpace M] {T : M → Type*}
  [∀ x, AddCommGroup (T x)] [∀ x, Module ℝ (T x)] [NormedAddCommGroup E] [NormedSpace ℝ E]

def params (E : Type*) [NormedAddCommGroup E] (B : ℝ) : Set (E × E × ℝ) :=
  sphere (0:E) 1 ×ˢ sphere (0:E) 1 ×ˢ Icc 0 (Real.sqrt B)

def localTest (f : ℝ → ∀ x, T x → T x → ℝ) (g : ℝ → ∀ x, Form (T x))
    (e : ∀ x, E →ₗ[ℝ] T x) (p : ℝ × M) (y : E × E × ℝ) : ℝ :=
  let d := direction (g p.1 p.2) (e p.2)
  f p.1 p.2 (d y.1) (y.2.2 • d y.2.1)

omit [TopologicalSpace M] in
theorem Loss.represent {f : ℝ → ∀ x, T x → T x → ℝ} {t : ℝ} {x : M}
    (a : Loss f (t,x)) (g : ℝ → ∀ x, Form (T x)) (e : ∀ x, E →ₗ[ℝ] T x)
    (hs : Function.Surjective (e x)) (pd : ∀ w, w ≠ 0 → 0 < g t x w w)
    (sc : ∀ (r : ℝ) (w z : T x), f t x (r • w) z = r^2 * f t x w z)
    {B : ℝ} (bound : ∀ w z, g t x w w = 1 → f t x w z ≤ 0 → g t x z z ≤ B) :
    ∃ y ∈ params E B, localTest f g e (t,x) y ≤ 0 := by
  obtain ⟨w,z,hw,hz⟩ := a.unit _ pd sc
  obtain ⟨u,hu,eu⟩ := direction_surjective _ _ hs w hw
  obtain ⟨v,hv,r,hr,ev⟩ := direction_ball _ _ pd hs w z hw (bound w z hw hz)
  refine ⟨(u,v,r),⟨hu,hv,hr⟩,?_⟩
  simp only [localTest,eu,ev]
  exact hz

theorem open_tests [ProperSpace E] (f : ℝ → ∀ x, T x → T x → ℝ)
    (g : ℝ → ∀ x, Form (T x)) (e : ∀ x, E →ₗ[ℝ] T x) (p : ℝ × M)
    (no : ¬Loss f p) (hi : ∀ᶠ q in 𝓝 p, Function.Bijective (e q.2))
    (pd : ∀ᶠ q in 𝓝 p, ∀ w, w ≠ 0 → 0 < g q.1 q.2 w w)
    (sc : ∀ᶠ q in 𝓝 p, ∀ (r : ℝ) (w z : T q.2), f q.1 q.2 (r • w) z = r^2 * f q.1 q.2 w z)
    {B : ℝ} (bound : ∀ᶠ q in 𝓝 p, ∀ w z, g q.1 q.2 w w = 1 → f q.1 q.2 w z ≤ 0 →
      g q.1 q.2 z z ≤ B)
    (hf : ∀ y ∈ params E B, ContinuousAt
      (fun z : (ℝ × M) × (E × E × ℝ) => localTest f g e z.1 z.2) (p,y)) :
    ∀ᶠ q in 𝓝 p, ¬Loss f q := by
  have compact : IsCompact (params E B) :=
    (isCompact_sphere _ _).prod ((isCompact_sphere _ _).prod isCompact_Icc)
  refine good_near compact (Loss f) no (localTest f g e) hf ?_ ?_
  · intro y hy h
    let d := direction (g p.1 p.2) (e p.2)
    refine ⟨d y.1,y.2.2 • d y.2.1,?_,h⟩
    have h1 : g p.1 p.2 (d y.1) (d y.1) = 1 :=
      direction_unit _ _ pd.self_of_nhds hi.self_of_nhds.1 hy.1
    intro h0
    simp [h0] at h1
  · filter_upwards [hi,pd,sc,bound] with q hq hpd hsc hb
    exact fun a => a.represent g e hq.2 hpd hsc hb

end AncientKRF.Harnack
