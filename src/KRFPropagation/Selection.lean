import KRFPropagation.Positive
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Uniform bounds from an obstruction to decay along sequences -/

noncomputable section
open Filter Set
open scoped Topology
namespace AncientKRF.Backward

/-- Select bad scales cofinally. No monotonicity of the function or of the
allowable sets of marks is imposed. The selected sets can be empty at
arbitrarily many scales. -/
theorem uniform_of_no_decay {X : Type*} (P : ℝ → X → Prop) (u : ℝ → X → ℝ)
    (hn : ∀ T > 0, ∀ x, P T x → 0 ≤ u T x)
    (exclude : ∀ (T : ℕ → ℝ) (p : ℕ → X), (∀ i, 0 < T i) →
      Tendsto T atTop atTop → (∀ i, P (T i) (p i)) →
      Tendsto (fun i => u (T i) (p i)) atTop (𝓝 0) → False) :
    ∃ d > (0:ℝ), ∀ᶠ T : ℝ in atTop, ∀ x, P T x → d ≤ u T x := by
  classical
  by_contra failure
  have bad (i : ℕ) : ∃ T : ℝ, (i:ℝ)+1 ≤ T ∧ ∃ x : X,
      P T x ∧ u T x < 1/((i:ℝ)+1) := by
    by_contra! h
    refine failure ⟨1/((i:ℝ)+1),by positivity,?_⟩
    filter_upwards [eventually_ge_atTop ((i:ℝ)+1)] with T hT
    exact h T hT
  choose T hT p hp hu using bad
  have ht (i : ℕ) : 0 < T i := lt_of_lt_of_le (by positivity) (hT i)
  have hlarge : Tendsto T atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    obtain ⟨n,hr⟩ := exists_nat_gt r
    filter_upwards [eventually_ge_atTop n] with i hi
    have he : (n:ℝ) ≤ (i:ℝ) := by exact_mod_cast hi
    linarith only [hT i,hr,he]
  refine exclude T p ht hlarge hp ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    (fun i => hn _ (ht i) _ (hp i)) (fun i => (hu i).le)

end AncientKRF.Backward
