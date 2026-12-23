import FullKRF.RealMinimizer
import FullKRF.RealVolume
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedLengthHamiltonJacobi

/-! # Hamilton–Jacobi inequalities at the terminal pole
Adapted from H03-continue KRFShrinker.{HamiltonJacobi}.
-/

/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/ReducedLengthHamiltonJacobi.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for the real case use the closed ancient Ricci flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/

/-! # Two-sided Hamilton–Jacobi tests at a terminal pole -/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.RealReduced
open AncientKRF.Reduced
set_option maxHeartbeats 3200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  (F : AncientFlow I M) {κ b T : ℝ}
  [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]

open Harnack.Height
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Multilinear.Coordinates

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
theorem terminal_dynamic
    (hF : RealControl F)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (p : M) (alpha : ℝ → M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha) :
    lCost F.S 0 p (alpha b) (b ^ 2) ≤
      lCost F.S 0 p (alpha a) (a ^ 2) + lRegularizedAction F.S 0 alpha a b := by
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  obtain ⟨K, _, hK⟩ := curvature_sq hF.bounded
  apply lCost_le_add_lRegularizedAction_of_curvature_bound_on_carrier F.S F.onPast (K^2) 0 ha hab
    (fun t ht ↦ ht.2) (fun t ht y ↦ hK t ht.2 y) p alpha halpha

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
private theorem terminal_upper_deriv
    (hF : RealControl F)
    {b d : ℝ} (hb : 0 < b)
    (p : M) (alpha : ℝ → M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    (phi : ℝ → ℝ) (hphi : HasDerivAt phi d b)
    (heq : lCost F.S 0 p (alpha b) (b ^ 2) = phi b)
    (hupper : ∀ᶠ a in 𝓝 b, lCost F.S 0 p (alpha a) (a ^ 2) ≤ phi a) :
    d ≤ lRegularizedLagrangian F.S 0 alpha b := by
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  have hlag : Continuous (fun a ↦ lRegularizedLagrangian F.S 0 alpha a) := by
    have h := lRegularizedLagrangian_continuousOn_carrier F.S F.onPast alpha halpha
    have hm : Continuous (fun a : ℝ => ((0 : ℝ),a)) := continuous_const.prodMk continuous_id
    have hh := h.comp_continuous hm (fun a => sub_nonpos.mpr (sq_nonneg a))
    exact hh
  apply DifferentialGeometry.Analysis.Integration.hasDerivAt_le_of_eventually_le_add_intervalIntegral hphi hlag
  filter_upwards [hupper.filter_mono nhdsWithin_le_nhds,
    (eventually_gt_nhds hb).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with a haupper ha hab
  rw [← heq]
  exact (terminal_dynamic F hF ha hab p alpha halpha).trans
    (add_le_add haupper le_rfl)

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
theorem cost_hj_upper_test_terminal
    (hF : RealControl F)
    {b : ℝ} (hb : 0 < b) (p q : M) (phi : ℝ → M → ℝ)
    (hphi : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M ↦ phi z.1 z.2) (b, q))
    (heq : lCost F.S 0 p q (b ^ 2) = phi b q)
    (hupper : ∀ᶠ z : ℝ × M in 𝓝 (b, q),
      lCost F.S 0 p z.2 (z.1 ^ 2) ≤ phi z.1 z.2) :
    deriv (fun a ↦ phi a q) b +
        (1 / 2 : ℝ) * (F.S.metric (-(b ^ 2))).inner q
          (gradientFun (F.S.metric (-(b ^ 2))) (phi b) q)
          (gradientFun (F.S.metric (-(b ^ 2))) (phi b) q) -
        2 * b ^ 2 * F.S.scalar (-(b ^ 2)) q ≤ 0 := by
  let g := F.S.metric (-(b ^ 2))
  let v := gradientFun g (phi b) q
  obtain ⟨eta, heta, _, heta0, hetav⟩ :=
    DifferentialGeometry.Geometry.Comparison.Variation.Curve.exists_smooth_curve
      q v Set.univ isOpen_univ (Set.mem_univ q)
  let alpha : ℝ → M := fun a ↦ eta (a - b)
  have hshift : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun a : ℝ ↦ a - b) :=
    contMDiff_id.sub contMDiff_const
  have halpha : ContMDiff 𝓘(ℝ, ℝ) I ∞ alpha := heta.comp hshift
  have halphab : alpha b = q := by simp only [alpha, sub_self, heta0]
  have halphav : mfderiv 𝓘(ℝ, ℝ) I alpha b 1 = v := by
    have h := mfderiv_comp_apply_of_eq b (heta.mdifferentiableAt (by simp))
      (hshift.mdifferentiableAt (by simp)) (sub_self b) (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) I alpha b 1 = _ at h
    rw [h]
    have hsd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun a : ℝ ↦ a - b) b 1 = 1 := by
      rw [mfderiv_eq_fderiv]
      change (fderiv ℝ (fun a : ℝ ↦ a - b) b) (1 : ℝ) = 1
      rw [fderiv_apply_one_eq_deriv]
      simpa only [id_eq] using ((hasDerivAt_id b).sub_const b).deriv
    erw [hsd]
    exact hetav
  have htime : HasDerivAt (fun a ↦ phi a (alpha b))
      (deriv (fun a ↦ phi a q) b) b := by
    rw [halphab]
    exact (hphi.comp b (mdifferentiableAt_id.prodMk mdifferentiableAt_const)).differentiableAt.hasDerivAt
  have hcurve := DifferentialGeometry.Analysis.Calculus.hasDerivAt_along_curve g
    (by simpa only [halphab] using hphi)
    (halpha.mdifferentiableAt (by simp)) htime
  have htend : Tendsto (fun a ↦ (a, alpha a)) (𝓝 b) (𝓝 (b, q)) := by
    simpa only [halphab, id_eq] using ((continuous_id.prodMk halpha.continuous).continuousAt (x := b)).tendsto
  have hbound := terminal_upper_deriv F hF hb p alpha
    (halpha.of_le (by simp)) (fun a ↦ phi a (alpha a)) hcurve
    (by simpa only [halphab] using heq) (htend.eventually hupper)
  simp only [lRegularizedLagrangian, DifferentialGeometry.Geometry.Metric.Defs.lVelocity, zero_sub] at hbound
  erw [halphav, halphab] at hbound
  change deriv (fun a ↦ phi a q) b + (1 / 2 : ℝ) * g.inner q v v -
    2 * b ^ 2 * F.S.scalar (-(b ^ 2)) q ≤ 0
  change deriv (fun a ↦ phi a q) b + g.inner q v v ≤
    (1 / 2 : ℝ) * g.inner q v v + 2 * b ^ 2 * F.S.scalar (-(b ^ 2)) q at hbound
  linarith

theorem cost_hj_lower_test_terminal
    (hF : RealControl F)
    {b : ℝ} (hb : 0 < b) (p q : M) (phi : ℝ → M → ℝ)
    (hphi : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M ↦ phi z.1 z.2) (b, q))
    (heq : lCost F.S 0 p q (b ^ 2) = phi b q)
    (hlower : ∀ᶠ z : ℝ × M in 𝓝 (b, q),
      phi z.1 z.2 ≤ lCost F.S 0 p z.2 (z.1 ^ 2)) :
    0 ≤ deriv (fun a ↦ phi a q) b +
        (1 / 2 : ℝ) * (F.S.metric (-(b ^ 2))).inner q
          (gradientFun (F.S.metric (-(b ^ 2))) (phi b) q)
          (gradientFun (F.S.metric (-(b ^ 2))) (phi b) q) -
        2 * b ^ 2 * F.S.scalar (-(b ^ 2)) q := by
  obtain ⟨alpha, halpha, hstart, hend, hcost⟩ :=
    terminal_minimizer F hF p q (sq_pos_of_pos hb)
  rw [Real.sqrt_sq hb.le] at hend hcost
  let g := F.S.metric (-(b ^ 2))
  have hlag : Continuous (fun a ↦ lRegularizedLagrangian F.S 0 alpha a) := by
    have h := lRegularizedLagrangian_continuousOn_carrier F.S F.onPast alpha halpha
    have hm : Continuous (fun a : ℝ => ((0 : ℝ),a)) := continuous_const.prodMk continuous_id
    have hh := h.comp_continuous hm (fun a => sub_nonpos.mpr (sq_nonneg a))
    exact hh
  have haction : HasDerivAt (fun a => lRegularizedAction F.S 0 alpha 0 a)
      (lRegularizedLagrangian F.S 0 alpha b) b :=
    intervalIntegral.integral_hasDerivAt_right (hlag.intervalIntegrable 0 b)
      hlag.stronglyMeasurable.stronglyMeasurableAtFilter hlag.continuousAt
  have htime : HasDerivAt (fun a ↦ phi a (alpha b))
      (deriv (fun a ↦ phi a q) b) b := by
    rw [hend]
    exact (hphi.comp b (mdifferentiableAt_id.prodMk mdifferentiableAt_const)).differentiableAt.hasDerivAt
  have hcurve := DifferentialGeometry.Analysis.Calculus.hasDerivAt_along_curve g
    (by simpa only [hend] using hphi)
    (halpha.mdifferentiableAt (by norm_num)) htime
  have htend : Tendsto (fun a ↦ (a, alpha a)) (𝓝 b) (𝓝 (b, q)) := by
    simpa only [hend, id_eq] using ((continuous_id.prodMk halpha.continuous).continuousAt (x := b)).tendsto
  have hmax : IsLocalMax (fun a => phi a (alpha a) - lRegularizedAction F.S 0 alpha 0 a) b := by
    filter_upwards [htend.eventually hlower, eventually_gt_nhds hb] with a ha hapos
    change phi a (alpha a) - lRegularizedAction F.S 0 alpha 0 a ≤
      phi b (alpha b) - lRegularizedAction F.S 0 alpha 0 b
    have hbound := lCost_le_lRegularizedAction_of_scalar_nonneg F.S (sq_nonneg a)
      (T := 0) (by
        intro t ht y
        exact (hF.scalar (sub_nonpos.mpr ht.1) y)) alpha halpha
    rw [Real.sqrt_sq hapos.le, hstart] at hbound
    rw [hend, hcost, heq]
    linarith
  have heqderiv := hmax.hasDerivAt_eq_zero (hcurve.sub haction)
  let v := mfderiv 𝓘(ℝ, ℝ) I alpha b 1
  let w := gradientFun g (phi b) (alpha b)
  have hsq := metric_inner_self_nonneg g (alpha b) (v - w)
  simp only [map_sub, sub_apply] at hsq
  have hsym := g.symm (alpha b) v w
  simp only [lRegularizedLagrangian, DifferentialGeometry.Geometry.Metric.Defs.lVelocity, zero_sub] at heqderiv
  change deriv (fun a ↦ phi a q) b + g.inner (alpha b) w v -
    ((1 / 2 : ℝ) * g.inner (alpha b) v v +
      2 * b ^ 2 * F.S.scalar (-(b ^ 2)) (alpha b)) = 0 at heqderiv
  have h := show 0 ≤ deriv (fun a ↦ phi a q) b +
      (1 / 2 : ℝ) * g.inner (alpha b) w w -
        2 * b ^ 2 * F.S.scalar (-(b ^ 2)) (alpha b) by nlinarith
  change 0 ≤ deriv (fun a ↦ phi a q) b +
    (1 / 2 : ℝ) * g.inner (alpha b) (gradientFun g (phi b) (alpha b))
      (gradientFun g (phi b) (alpha b)) - 2 * b ^ 2 * F.S.scalar (-(b ^ 2)) (alpha b) at h
  rw [hend] at h
  exact h

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] in
private theorem hamiltonian_square_root_rescaling
    {tau : ℝ} (htau : 0 < tau) (q : M) (phi : ℝ → M → ℝ)
    (hphi : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M ↦ phi z.1 z.2) (tau, q)) :
    let b := Real.sqrt tau
    let psi : ℝ → M → ℝ := fun a y ↦ 2 * a * phi (a ^ 2) y
    deriv (fun a ↦ psi a q) b +
        (1 / 2 : ℝ) * (F.S.metric (-(b ^ 2))).inner q
          (gradientFun (F.S.metric (-(b ^ 2))) (psi b) q)
          (gradientFun (F.S.metric (-(b ^ 2))) (psi b) q) -
        2 * b ^ 2 * F.S.scalar (-(b ^ 2)) q =
      4 * tau * (deriv (fun a ↦ phi a q) tau +
        (1 / 2 : ℝ) * (F.S.metric (-tau)).inner q
          (gradientFun (F.S.metric (-tau)) (phi tau) q)
          (gradientFun (F.S.metric (-tau)) (phi tau) q) -
        (1 / 2 : ℝ) * F.S.scalar (-tau) q + phi tau q / (2 * tau)) := by
  let b := Real.sqrt tau
  have hb : 0 < b := Real.sqrt_pos.mpr htau
  have hb2 : b ^ 2 = tau := Real.sq_sqrt htau.le
  let psi : ℝ → M → ℝ := fun a y ↦ 2 * a * phi (a ^ 2) y
  have htime : HasDerivAt (fun a ↦ phi a q) (deriv (fun a ↦ phi a q) tau) tau := by
    have htmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun a ↦ phi a q) tau :=
      hphi.comp tau (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    exact htmd.differentiableAt.hasDerivAt
  have hpsitime : HasDerivAt (fun a ↦ psi a q)
      (2 * phi tau q + 4 * tau * deriv (fun a ↦ phi a q) tau) b := by
    have htimeb : HasDerivAt (fun a ↦ phi a q) (deriv (fun a ↦ phi a q) tau) (b ^ 2) := by
      rw [hb2]
      exact htime
    have hsq : HasDerivAt (fun a : ℝ ↦ a ^ 2) (2 * b) b := by
      simpa using hasDerivAt_pow 2 b
    have h := ((hasDerivAt_id b).const_mul 2).mul (htimeb.comp b (h := fun a : ℝ ↦ a ^ 2) hsq)
    apply h.congr_deriv
    simp only [id_eq, Function.comp_apply, hb2, mul_one]
    calc
      2 * phi tau q + 2 * b * (deriv (fun a ↦ phi a q) tau * (2 * b)) =
          2 * phi tau q + 4 * b ^ 2 * deriv (fun a ↦ phi a q) tau := by ring
      _ = _ := by rw [hb2]
  have hspace : MDifferentiableAt I 𝓘(ℝ, ℝ) (phi tau) q :=
    hphi.comp q (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hgrad : gradientFun (F.S.metric (-(b ^ 2))) (psi b) q =
      (2 * b) • gradientFun (F.S.metric (-tau)) (phi tau) q := by
    rw [hb2]
    change gradientFun (F.S.metric (-tau)) ((2 * b) • phi (b ^ 2)) q = _
    rw [hb2, gradientFun_const_smul _ _ hspace]
  change deriv (fun a ↦ psi a q) b + _ - _ = _
  rw [hpsitime.deriv, hgrad, hb2,
    DifferentialGeometry.SmoothRiemannianMetric.metric_inner_smul_self]
  have hs : (2 * b) ^ 2 = 4 * tau := by nlinarith [hb2]
  rw [hs]
  field_simp
  ring

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
theorem length_hj_upper_test_terminal
    (hF : RealControl F)
    {tau : ℝ} (htau : 0 < tau) (p q : M) (phi : ℝ → M → ℝ)
    (hphi : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M ↦ phi z.1 z.2) (tau, q))
    (heq : redLength F.S 0 p q tau = phi tau q)
    (hupper : ∀ᶠ z : ℝ × M in 𝓝 (tau, q),
      redLength F.S 0 p z.2 z.1 ≤ phi z.1 z.2) :
    deriv (fun a ↦ phi a q) tau +
        (1 / 2 : ℝ) * (F.S.metric (-tau)).inner q
          (gradientFun (F.S.metric (-tau)) (phi tau) q)
          (gradientFun (F.S.metric (-tau)) (phi tau) q) -
        (1 / 2 : ℝ) * F.S.scalar (-tau) q + phi tau q / (2 * tau) ≤ 0 := by
  let b := Real.sqrt tau
  have hb : 0 < b := Real.sqrt_pos.mpr htau
  have hb2 : b ^ 2 = tau := Real.sq_sqrt htau.le
  let psi : ℝ → M → ℝ := fun a y ↦ 2 * a * phi (a ^ 2) y
  have hmap : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I)
      (fun z : ℝ × M ↦ (z.1 ^ 2, z.2)) (b, q) :=
    (mdifferentiableAt_fst.pow 2).prodMk mdifferentiableAt_snd
  have hcomp : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M ↦ phi (z.1 ^ 2) z.2) (b, q) := by
    exact hphi.comp_of_eq (b, q) hmap (by rw [hb2])
  have hpsi : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M ↦ psi z.1 z.2) (b, q) :=
    (mdifferentiableAt_const.mul mdifferentiableAt_fst).mul hcomp
  have hscale (a : ℝ) (ha : 0 < a) (y : M) :
      lCost F.S 0 p y (a ^ 2) = 2 * a * redLength F.S 0 p y (a ^ 2) := by
    simp only [redLength, Real.sqrt_sq ha.le]
    field_simp
  have hpsieq : lCost F.S 0 p q (b ^ 2) = psi b q := by
    change lCost F.S 0 p q (b ^ 2) = 2 * b * phi (b ^ 2) q
    rw [hscale b hb q, hb2, heq]
  have htend : Tendsto (fun z : ℝ × M ↦ (z.1 ^ 2, z.2))
      (𝓝 (b, q)) (𝓝 (tau, q)) := by
    simpa only [hb2] using hmap.continuousAt.tendsto
  have hpsiupper : ∀ᶠ z : ℝ × M in 𝓝 (b, q),
      lCost F.S 0 p z.2 (z.1 ^ 2) ≤ psi z.1 z.2 := by
    have hpos : ∀ᶠ z : ℝ × M in 𝓝 (b, q), 0 < z.1 :=
      (continuous_fst.continuousAt.tendsto).eventually (eventually_gt_nhds hb)
    filter_upwards [htend.eventually hupper, hpos] with z hz hzp
    rw [hscale z.1 hzp z.2]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  have hHJ := cost_hj_upper_test_terminal F hF hb p q psi
    hpsi hpsieq hpsiupper
  rw [hamiltonian_square_root_rescaling F htau q phi hphi] at hHJ
  exact nonpos_of_mul_nonpos_right hHJ (by positivity)

theorem length_hj_lower_test_terminal
    (hF : RealControl F)
    {tau : ℝ} (htau : 0 < tau) (p q : M) (phi : ℝ → M → ℝ)
    (hphi : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M ↦ phi z.1 z.2) (tau, q))
    (heq : redLength F.S 0 p q tau = phi tau q)
    (hlower : ∀ᶠ z : ℝ × M in 𝓝 (tau, q),
      phi z.1 z.2 ≤ redLength F.S 0 p z.2 z.1) :
    0 ≤ deriv (fun a ↦ phi a q) tau +
        (1 / 2 : ℝ) * (F.S.metric (-tau)).inner q
          (gradientFun (F.S.metric (-tau)) (phi tau) q)
          (gradientFun (F.S.metric (-tau)) (phi tau) q) -
        (1 / 2 : ℝ) * F.S.scalar (-tau) q + phi tau q / (2 * tau) := by
  let b := Real.sqrt tau
  have hb : 0 < b := Real.sqrt_pos.mpr htau
  have hb2 : b ^ 2 = tau := Real.sq_sqrt htau.le
  let psi : ℝ → M → ℝ := fun a y ↦ 2 * a * phi (a ^ 2) y
  have hmap : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I)
      (fun z : ℝ × M ↦ (z.1 ^ 2, z.2)) (b, q) :=
    (mdifferentiableAt_fst.pow 2).prodMk mdifferentiableAt_snd
  have hcomp : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M ↦ phi (z.1 ^ 2) z.2) (b, q) := by
    exact hphi.comp_of_eq (b, q) hmap (by rw [hb2])
  have hpsi : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M ↦ psi z.1 z.2) (b, q) :=
    (mdifferentiableAt_const.mul mdifferentiableAt_fst).mul hcomp
  have hscale (a : ℝ) (ha : 0 < a) (y : M) :
      lCost F.S 0 p y (a ^ 2) = 2 * a * redLength F.S 0 p y (a ^ 2) := by
    simp only [redLength, Real.sqrt_sq ha.le]
    field_simp
  have hpsieq : lCost F.S 0 p q (b ^ 2) = psi b q := by
    change lCost F.S 0 p q (b ^ 2) = 2 * b * phi (b ^ 2) q
    rw [hscale b hb q, hb2, heq]
  have htend : Tendsto (fun z : ℝ × M ↦ (z.1 ^ 2, z.2))
      (𝓝 (b, q)) (𝓝 (tau, q)) := by
    simpa only [hb2] using hmap.continuousAt.tendsto
  have hpsilower : ∀ᶠ z : ℝ × M in 𝓝 (b, q),
      psi z.1 z.2 ≤ lCost F.S 0 p z.2 (z.1 ^ 2) := by
    have hpos : ∀ᶠ z : ℝ × M in 𝓝 (b, q), 0 < z.1 :=
      (continuous_fst.continuousAt.tendsto).eventually (eventually_gt_nhds hb)
    filter_upwards [htend.eventually hlower, hpos] with z hz hzp
    rw [hscale z.1 hzp z.2]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  have hHJ := cost_hj_lower_test_terminal F hF hb p q psi
    hpsi hpsieq hpsilower
  rw [hamiltonian_square_root_rescaling F htau q phi hphi] at hHJ
  exact nonneg_of_mul_nonneg_right hHJ (by positivity)

theorem length_hj_of_mdifferentiableAt_terminal
    (hF : RealControl F)
    {tau : ℝ} (htau : 0 < tau) (p q : M)
    (h : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M ↦ redLength F.S 0 p z.2 z.1) (tau, q)) :
    2 * deriv (fun a ↦ redLength F.S 0 p q a) tau +
        (F.S.metric (-tau)).inner q
          (gradientFun (F.S.metric (-tau)) (fun y => redLength F.S 0 p y tau) q)
          (gradientFun (F.S.metric (-tau)) (fun y => redLength F.S 0 p y tau) q) -
        F.S.scalar (-tau) q + redLength F.S 0 p q tau / tau = 0 := by
  have hu := length_hj_upper_test_terminal F hF htau p q
    (fun a y => redLength F.S 0 p y a) h rfl (Eventually.of_forall (fun _ => le_rfl))
  have hl := length_hj_lower_test_terminal F hF htau p q
    (fun a y => redLength F.S 0 p y a) h rfl (Eventually.of_forall (fun _ => le_rfl))
  have heq := le_antisymm hu hl
  simp only [div_eq_mul_inv, mul_inv_rev] at heq ⊢
  linarith

end AncientKRF.RealReduced
end
