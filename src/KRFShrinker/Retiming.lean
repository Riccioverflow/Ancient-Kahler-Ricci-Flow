/-
Adapted from DifferentialGeometry, LGeometry/Action/Regularized/Retiming.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for H03: keep an additive, time-weighted scalar error in the
pointwise comparison and integrate it along the retimed curve.
-/
import KRFShrinker.ScalarScale
import KRFShrinker.Minimizer

/-! # Retiming a terminal minimizer at a shorter backward time -/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.Reduced
set_option maxHeartbeats 1400000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ b T : ℝ}
  [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]

open Harnack.Height
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

omit [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem action_mul_error
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b c a R : ℝ} (ha : 0 ≤ a) (hc : 1 ≤ c)
    (hsource : ∀ s ∈ Icc 0 a, b - s ^ 2 ∈ D.carrier)
    (htarget : ∀ s ∈ Icc 0 (c * a), -(s ^ 2) ∈ D.carrier)
    (hmetric : ∀ s ∈ Icc 0 a, ∀ x : M, ∀ v : TangentSpace I x,
      (S.metric (b - s ^ 2)).inner x v v ≤
        (S.metric (-((c * s) ^ 2))).inner x v v)
    (hscalar : ∀ s ∈ Icc 0 a, ∀ x : M,
      s^2 * S.scalar (b - s ^ 2) x ≤ s^2 * S.scalar (-((c * s) ^ 2)) x + R)
    (hnonneg : ∀ s ∈ Icc 0 a, ∀ x : M,
      0 ≤ S.scalar (-((c * s) ^ 2)) x)
    (alpha : ℝ → M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha) :
    lRegularizedAction S b (fun s => alpha (c * s)) 0 a ≤
      c * lRegularizedAction S 0 alpha 0 (c * a) + 2 * R * a := by
  have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hc2 : 1 ≤ c ^ 2 := by nlinarith
  have hbeta : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun s => alpha (c * s)) :=
    halpha.comp (contDiff_const.mul contDiff_id).contMDiff
  have hsourceCont :
      ContinuousOn (lRegularizedLagrangian S b (fun s => alpha (c * s))) (Icc 0 a) := by
    have h := lRegularizedLagrangian_continuousOn_carrier S hS
      (fun s => alpha (c * s)) hbeta
    simpa only [Function.comp_def, id_eq] using
      h.comp (continuous_const.prodMk continuous_id).continuousOn hsource
  have htargetCont : ContinuousOn (lRegularizedLagrangian S 0 alpha) (Icc 0 (c * a)) := by
    have h := lRegularizedLagrangian_continuousOn_carrier S hS alpha halpha
    apply h.comp (continuous_const.prodMk continuous_id).continuousOn
    intro s hs
    change 0 - s ^ 2 ∈ D.carrier
    simpa only [zero_sub] using htarget s hs
  have hscaledCont :
      ContinuousOn (fun s => lRegularizedLagrangian S 0 alpha (c * s)) (Icc 0 a) :=
    htargetCont.comp (continuous_const.mul continuous_id).continuousOn
      (fun s hs => ⟨mul_nonneg hcpos.le hs.1,
        mul_le_mul_of_nonneg_left hs.2 hcpos.le⟩)
  have hpoint (s : ℝ) (hs : s ∈ Icc 0 a) :
      lRegularizedLagrangian S b (fun r => alpha (c * r)) s ≤
        c ^ 2 * lRegularizedLagrangian S 0 alpha (c * s) + 2 * R := by
    have hv := DifferentialGeometry.Geometry.Metric.Defs.lVelocity_comp_mul_of_mdifferentiableAt alpha c s
      ((halpha.mdifferentiable (by simp)).mdifferentiableAt)
    have hquad :
        (S.metric (b - s ^ 2)).inner (alpha (c * s))
          (c • DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (c * s))
          (c • DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (c * s)) =
        c ^ 2 * (S.metric (b - s ^ 2)).inner (alpha (c * s))
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (c * s))
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (c * s)) := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    have hkin := mul_le_mul_of_nonneg_left
      (hmetric s hs (alpha (c * s)) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (c * s)))
      (sq_nonneg c)
    have hscal := hscalar s hs (alpha (c * s))
    have hfactor : 1 ≤ c ^ 2 * c ^ 2 :=
      one_le_mul_of_one_le_of_one_le hc2 hc2
    have hpot := mul_le_mul_of_nonneg_right hfactor
      (mul_nonneg (by positivity : 0 ≤ 2 * s ^ 2) (hnonneg s hs (alpha (c * s))))
    dsimp only [lRegularizedLagrangian]
    rw [hv, hquad]
    simp only [zero_sub] at *
    linarith only [hpot,hkin,hscal]
  have h₁ := (hscaledCont.intervalIntegrable_of_Icc (μ := volume) ha).const_mul (c ^ 2)
  have h₂ : IntervalIntegrable (fun _ : ℝ => 2 * R) volume 0 a := intervalIntegrable_const
  have hint := intervalIntegral.integral_mono_on (μ := volume) ha
    (hsourceCont.intervalIntegrable_of_Icc ha) (h₁.add h₂) hpoint
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left _ hcpos.ne', mul_zero, smul_eq_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  change lRegularizedAction S b (fun s => alpha (c * s)) 0 a ≤
    c ^ 2 * (c⁻¹ * lRegularizedAction S 0 alpha 0 (c * a)) + a * (2 * R) at hint
  exact hint.trans_eq (by rw [← mul_assoc, show c ^ 2 * c⁻¹ = c by field_simp, mul_comm a])

/-- A single additive correction makes the time-weighted reduced length monotone. -/
def TimeCorrection (F : AncientFlow I M) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ p y : M, ∀ a s : ℝ, 0 < a → a ≤ s →
    (redLength F.S 0 p y (a^2) + D) * a^2 ≤
      (redLength F.S 0 p y (s^2) + D) * s^2

theorem time_correction (h : F.KappaSolution J κ) (hi : F.IsTypeI) :
    ∃ D : ℝ, TimeCorrection F D := by
  obtain ⟨R,hR,hsc⟩ := scalar_retime hi
  refine ⟨R,hR,fun p y a s ha has => ?_⟩
  have hs := ha.trans_le has
  let c := s/a
  have hc : 1 ≤ c := (one_le_div ha).mpr has
  have he : c*a = s := div_mul_cancel₀ _ ha.ne'
  obtain ⟨α,hα,hp,hy,hact⟩ := terminal_minimizer F h p y (sq_pos_of_pos hs)
  rw [Real.sqrt_sq hs.le] at hy hact
  have hm (r : ℝ) (_ : r ∈ Icc 0 a) (x : M) (v : TangentSpace I x) :
      (F.S.metric (0-r^2)).inner x v v ≤
        (F.S.metric (-((c*r)^2))).inner x v v := by
    have hr : r^2 ≤ (c*r)^2 := by
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
    exact inner_mono h x v (show -((c*r)^2) ≤ 0 from neg_nonpos.mpr (sq_nonneg _))
      (show 0-r^2 ≤ 0 from sub_nonpos.mpr (sq_nonneg _)) (by linarith)
  have hr := action_mul_error F.S F.onPast (b := 0) (R := R*(c^2-1)) ha.le hc
    (fun r _ => show 0-r^2 ≤ 0 from sub_nonpos.mpr (sq_nonneg _))
    (fun r _ => show -(r^2) ≤ 0 from neg_nonpos.mpr (sq_nonneg _))
    hm (fun r _ x => by rw [zero_sub]; exact hsc c hc r x)
    (fun r _ x => (h.curvature (neg_nonpos.mpr (sq_nonneg _)) x).1) α hα
  rw [he,hact] at hr
  have hb : ContMDiff 𝓘(ℝ,ℝ) I 1 (fun r => α (c*r)) :=
    hα.comp (contDiff_const.mul contDiff_id).contMDiff
  have ht := lCost_le_lRegularizedAction_of_scalar_nonneg F.S (T := 0) (sq_nonneg a)
    (fun _ hu x => (h.curvature (sub_nonpos.mpr hu.1) x).1) _ hb
  simp only [Real.sqrt_sq ha.le,mul_zero,hp,he,hy] at ht
  have ht' := ht.trans hr
  rw [redLength,redLength,Real.sqrt_sq ha.le,Real.sqrt_sq hs.le]
  dsimp [c] at ht'
  field_simp at ht' ⊢
  linarith only [ht']

end AncientKRF.Reduced
end
