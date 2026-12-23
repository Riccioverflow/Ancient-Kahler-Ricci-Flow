import KRFParallel.Bound
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The linear system for a parallel endomorphism

Use the order Γ(v)(w) for differentiation in direction v of a constant
coordinate field w. The induced equation is DT(v) = T Γ(v) - Γ(v) T.
-/
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace AncientKRF.Parallel
set_option maxHeartbeats 800000

variable {ι E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι}

theorem tendsto_operator {A : ι → E →L[ℝ] W} {B : E →L[ℝ] W}
    (h : ∀ v, Tendsto (fun i => A i v) l (𝓝 (B v))) : Tendsto A l (𝓝 B) := by
  let b := Module.finBasis ℝ E
  let T := fun j => ContinuousLinearMap.smulRightL ℝ E W (b.coord j).toContinuousLinearMap
  have expand (u : E →L[ℝ] W) : ∑ j, T j (u (b j)) = u := by
    ext v
    rw [sum_apply]
    change ∑ j, b.coord j v • u (b j) = u v
    simp only [Module.Basis.coord_apply, ← map_smul, ← map_sum, b.sum_repr]
  have hsum := tendsto_finsetSum Finset.univ fun j _ =>
    ((T j).continuous.tendsto _).comp (h (b j))
  simpa only [Function.comp_apply,expand] using hsum

abbrev End (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E
abbrev Coeff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] End E

def action (Γ : Coeff E) : End E →L[ℝ] Coeff E :=
  let c := ContinuousLinearMap.compL ℝ E E E
  (ContinuousLinearMap.compL ℝ E (End E) (End E)).flip Γ |>.comp (c - c.flip)

omit [FiniteDimensional ℝ E] in
theorem action_apply (Γ : Coeff E) (T : End E) (v w : E) :
    action Γ T v w = T (Γ v w) - Γ v (T w) := rfl

theorem action_smooth {s : Set E} {Γ : E → Coeff E} (h : ContDiffOn ℝ ∞ Γ s) :
    ContDiffOn ℝ ∞ (fun x => action (Γ x)) s := by
  refine contDiffOn_clm_apply.mpr fun T => contDiffOn_clm_apply.mpr fun v =>
    contDiffOn_clm_apply.mpr fun w => ?_
  simp only [action_apply]
  exact (contDiffOn_const.clm_apply ((h.clm_apply contDiffOn_const).clm_apply contDiffOn_const)).sub
    ((h.clm_apply contDiffOn_const).clm_apply contDiffOn_const)

theorem action_limit {Γ : ι → Coeff E} {γ : Coeff E} (h : Tendsto Γ l (𝓝 γ)) :
    Tendsto (fun i => action (Γ i)) l (𝓝 (action γ)) := by
  refine tendsto_operator fun T => tendsto_operator fun v => tendsto_operator fun w => ?_
  simp only [action_apply]
  have hv := ((ContinuousLinearMap.apply ℝ (End E) v).continuous.tendsto _).comp h
  have hw (u : E) : Tendsto (fun i => Γ i v u) l (𝓝 (γ v u)) :=
    ((ContinuousLinearMap.apply ℝ E u).continuous.tendsto _).comp hv
  exact ((T.continuous.tendsto _).comp (hw w)).sub (hw (T w))

/-- The checked local equation applies also to varying connections.
The neighbourhood on which the equation holds may depend on the index. -/
theorem parallel_limit [l.NeBot] {s : Set E} (hs : IsOpen s)
    {Γ : ι → E → Coeff E} {γ : E → Coeff E}
    {F : ι → E → End E} {T : E → End E}
    (hγ : ContDiffOn ℝ ∞ γ s)
    (hΓ : ∀ x ∈ s, Tendsto (fun p : ι × E => Γ p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (γ x)))
    (hT : ∀ x ∈ s, ∀ v, Tendsto (fun i => F i x v) l (𝓝 (T x v)))
    (hD : ∀ x ∈ s, ∀ᶠ p in l ×ˢ 𝓝 x,
      HasFDerivAt (F p.1) (action (Γ p.1 p.2) (F p.1 p.2)) p.2) :
    ContDiffOn ℝ ∞ T s ∧ ∀ x ∈ s, HasFDerivAt T (action (γ x) (T x)) x :=
  LocalEquation.smooth_of_equation (f := F) (A := fun i x => action (Γ i x))
    hs (action_smooth hγ) (fun x hx => tendsto_operator (hT x hx))
    (fun x hx => action_limit (hΓ x hx)) hD

end AncientKRF.Parallel
