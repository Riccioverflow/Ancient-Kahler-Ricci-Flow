import KRFExperiment.Flow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Passage to ancient time in Proposition 3.16

The differential Harnack inequality is a hypothesis. The scalar and norm
are both those of the same evolving metric.
-/
namespace AncientKRF
open Set
variable {X : Type*}
def StripHarnack (R : ℝ → X → ℝ) : Prop :=
  ∀ (a s t : ℝ), a < s → s ≤ t → t ≤ 0 →
    ∀ x, (s-a)*R s x ≤ (t-a)*R t x

/-- An explicit sufficiently remote initial time replaces taking a limit. -/
theorem StripHarnack.ancient {R : ℝ → X → ℝ} (H : StripHarnack R)
    {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0) (x : X) : R s x ≤ R t x := by
  by_contra! bad
  have hD : 0 < R s x - R t x := sub_pos.mpr bad
  let b := (s * R s x - t * R t x) / (R s x - R t x)
  let a := min s b - 1
  have h1 : a < s := sub_lt_self _ zero_lt_one |>.trans_le (min_le_left s b)
  have h2 : a < b := sub_lt_self _ zero_lt_one |>.trans_le (min_le_right s b)
  have strict := (lt_div_iff₀ hD).mp h2
  linarith [H a s t h1 hst ht x]

/-- Final step of Proposition 3.16. The same reasoning applies to the compact
branch of Theorem 1.1 if a bound on the terminal slice is supplied. -/
theorem uniform_from_terminal {R K : ℝ → X → ℝ} {B C : ℝ}
    (h0 : ∀ x, R 0 x ≤ B) (hc : 0 ≤ C)
    (pinch : ∀ t ≤ 0, ∀ x, K t x ≤ C * R t x)
    (H : StripHarnack R) (t : ℝ) (ht : t ≤ 0) (x : X) : K t x ≤ C * B :=
  (pinch t ht x).trans (mul_le_mul_of_nonneg_left
    ((H.ancient ht le_rfl x).trans (h0 x)) hc)

/-- The fixed-space-point form of the trace inequality after multiplication
by the positive elapsed time. -/
def DifferentialHarnack {X : Type*} (R : ℝ → X → ℝ) : Prop :=
  ∀ a : ℝ, a < 0 → ∀ x : X, ContinuousOn (fun u => R u x) (Icc a 0) ∧
    ∀ u ∈ Ioo a 0, ∃ r : ℝ, HasDerivAt (fun v => R v x) r u ∧
      0 ≤ R u x + (u-a)*r

theorem DifferentialHarnack.integrate {X : Type*} {R : ℝ → X → ℝ}
    (H : DifferentialHarnack R) : StripHarnack R := by
  intro a s t has hst ht x
  obtain ⟨cont,diff⟩ := H a (has.trans_le (hst.trans ht)) x
  let f : ℝ → ℝ := fun u => (u-a)*R u x
  have hf : ContinuousOn f (Icc a 0) := (continuousOn_id.sub continuousOn_const).mul cont
  have dp (u : ℝ) (hu : u ∈ interior (Icc a 0)) :
      ∃ r : ℝ, HasDerivAt f r u ∧ 0 ≤ r := by
    rw [interior_Icc] at hu
    obtain ⟨r,hr,hr'⟩ := diff u hu
    refine ⟨_, ((hasDerivAt_id' u).sub_const a).mul hr, ?_⟩
    simpa using hr'
  have mono : MonotoneOn f (Icc a 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf ?_ ?_
    · intro u hu
      obtain ⟨_,h,_⟩ := dp u hu
      exact h.differentiableAt.differentiableWithinAt
    · intro u hu
      obtain ⟨_,h,h'⟩ := dp u hu
      rw [h.deriv]
      exact h'
  exact mono ⟨has.le,hst.trans ht⟩ ⟨has.le.trans hst,ht⟩ hst

open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- The remaining geometric inputs are displayed in the statement. -/
theorem AncientFlow.kappa_of_terminal {F : AncientFlow I M} {J : TangentJ I M} {κ B : ℝ}
    (hk : F.Kahler J) (hb : F.HasBK J) (hn : F.Noncollapsed κ)
    (h0 : ∀ x, F.S.scalar 0 x ≤ B) (hd : DifferentialHarnack F.S.scalar) :
    F.KappaSolution J κ := by
  refine ⟨hk, hb, ?_, hn⟩
  let C := 2 * (Module.finrank ℝ E : ℝ)^2
  refine ⟨max 0 (C * B), le_max_left _ _, ?_⟩
  intro t ht x
  apply le_trans _ (le_max_right _ _)
  exact uniform_from_terminal (K := fun u => rmNorm (F.S.metric u)) h0
    (show 0 ≤ C by unfold C; positivity) (fun _ hu y => (curvature hk hb hu y).2)
    hd.integrate t ht x

end AncientKRF
