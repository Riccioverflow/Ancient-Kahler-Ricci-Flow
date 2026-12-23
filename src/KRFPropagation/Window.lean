import KRFPropagation.Cost

/-! # A uniform positive lower bound for the reduced length

The estimates concern arbitrary comparison curves. Existence of minimizers
and differentiability of reduced length are unnecessary.
-/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.Reduced
set_option maxHeartbeats 900000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ b K a d T : ℝ} {γ : ℝ → M}

variable [ConnectedSpace M]

/-- Low total action traps the curve in the parabolic region where
the earlier scalar lower bound is available. All distances in this
lemma are measured with one metric. -/
theorem trap (h : F.KappaSolution J κ) (hb : b ≤ 0)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I 1 γ) {q : M} (hd : 0 < d)
    (hc : Harnack.Height.radius F.S (γ 0) b q ≤ d/4)
    (hsmall : lRegularizedAction F.S b γ 0 d < d/32)
    {r : ℝ} (hr : r ∈ Icc (d/2) d) :
    (Harnack.Height.radius F.S (γ r) b q)^2 ≤ r^2-b := by
  have hv : 0 ≤ r := (half_pos hd).le.trans hr.1
  have he := prefix_radius h hb hγ hv hr.2
  have hn := action_nonneg h hb γ hd.le
  have hu := mul_le_mul_of_nonneg_right hr.2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn)
  have hs := mul_lt_mul_of_pos_left hsmall hd
  have h1 : Harnack.Height.radius F.S (γ 0) b (γ r) ≤ d/4 := by
    have h2 : (Harnack.Height.radius F.S (γ 0) b (γ r))^2 < (d/4)^2 := by
      linarith only [he,hu,hs]
    by_contra! hlarge
    exact h2.not_ge (pow_le_pow_left₀ (by positivity) hlarge.le 2)
  have hdist : Harnack.Height.radius F.S (γ r) b q ≤ d/2 := by
    unfold Harnack.Height.radius at h1 hc ⊢
    rw [riemannianEDistOf_comm _ (γ 0) (γ r)] at h1
    refine (riemannianEDistOf_toReal_triangle _ _ (γ 0) _
      (riemannianEDistOf_ne_top _ _ _) (riemannianEDistOf_ne_top _ _ _)).trans ?_
    linarith only [h1,hc]
  have hr' := hdist.trans hr.1
  exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hr' 2).trans
    (by linarith only [hb])

/-- The last half of the regularized interval alone accounts for the
required action, unless the kinetic energy has already done so. -/
theorem action_gap (h : F.KappaSolution J κ) (hb : b ≤ 0)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I 1 γ) {q : M} (hd : 0 < d) (ht : -b ≤ (d/2)^2)
    (hc : Harnack.Height.radius F.S (γ 0) b q ≤ d/4)
    {δ : ℝ} (hl : ∀ u ≥ (d/2)^2, ∀ z,
        (Harnack.Height.radius F.S z b q)^2 ≤ u → δ ≤ u * F.S.scalar (-u) z) :
    min (1/64:ℝ) (δ/4) * (2*d) ≤ lRegularizedAction F.S b γ 0 d := by
  by_contra! hfail
  have hy := mul_le_mul_of_nonneg_right (min_le_left (1/64:ℝ) (δ/4))
    (show 0 ≤ 2*d by positivity)
  have hbad : lRegularizedAction F.S b γ 0 d < d/32 := by linarith only [hfail,hy]
  have hlow (r : ℝ) (hr : r ∈ Icc (d/2) d) :
      δ ≤ lRegularizedLagrangian F.S b γ r := by
    have h2 := pow_le_pow_left₀ (half_pos hd).le hr.1 2
    have hs : (d/2)^2 ≤ r^2-b := by linarith only [h2,hb]
    have hk := hl (r^2-b) hs (γ r) (trap h hb hγ hd hc hbad hr)
    rw [neg_sub] at hk
    have hn := (h.curvature ((sub_le_self b (sq_nonneg r)).trans hb) (γ r)).1
    refine hk.trans (le_trans ?_ (potential_le (F := F) b γ r))
    exact mul_le_mul_of_nonneg_right (by linarith only [ht,h2]) hn
  have hw := intervalIntegral.integral_mono_on (by linarith : d/2 ≤ d)
    (intervalIntegrable_const (c := δ)) (integrable F hb hγ (d/2) d) hlow
  rw [intervalIntegral.integral_const,smul_eq_mul] at hw
  change (d-d/2)*δ ≤ lRegularizedAction F.S b γ (d/2) d at hw
  have hadd := lRegularizedAction_add F.S b γ 0 (d/2) d
    (integrable F hb hγ 0 _) (integrable F hb hγ _ d)
  have hstart := action_nonneg h hb γ (half_pos hd).le
  have hlast := mul_le_mul_of_nonneg_right (min_le_right (1/64:ℝ) (δ/4))
    (show 0 ≤ 2*d by positivity)
  linarith only [hadd,hstart,hlast,hfail,hw]

end AncientKRF.Reduced
