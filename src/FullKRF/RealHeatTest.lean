import FullKRF.RealTrace
import FullKRF.RealHJ
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardFlowHeatTest

/-! # Pullback of conjugate heat and Hamilton–Jacobi tests
Adapted from H03-continue KRFShrinker.{HeatTest,Pullback}.
-/

/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/ReducedLengthHeatTest.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for the real case use the closed ancient Ricci flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/

/-! # Conjugate heat inequality in the test-function sense at pole zero -/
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

theorem conjugate_heat_lower_test
    (hF : RealControl F) (hi : F.IsTypeI) {tau : ℝ} (htau : 0 < tau)
    (p q : M) (phi : ℝ × M → ℝ)
    (hphi : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 phi (tau, q))
    (hmin : IsLocalMin (fun z : ℝ × M => redLength F.S 0 p z.2 z.1 - phi z) (tau, q)) :
    0 ≤ deriv (fun t => phi (t, q)) tau -
      laplacian (I := I) (leviCivitaConnection (I := I) (F.S.metric (-tau))) (F.S.metric (-tau))
        (fun y => phi (tau, y)) q +
      (F.S.metric (-tau)).inner q
        (gradientFun (F.S.metric (-tau)) (fun y => phi (tau, y)) q)
        (gradientFun (F.S.metric (-tau)) (fun y => phi (tau, y)) q) -
      F.S.scalar (-tau) q + (Module.finrank ℝ E : ℝ) / (2 * tau) := by
  let c := redLength F.S 0 p q tau - phi (tau, q)
  let psi : ℝ → M → ℝ := fun t y => phi (t, y) + c
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) phi (tau, q) :=
    hphi.mdifferentiableAt (by norm_num)
  have hpsi : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M => psi z.1 z.2) (tau, q) := hd.add mdifferentiableAt_const
  have heq : redLength F.S 0 p q tau = psi tau q := by dsimp [psi, c]; ring
  have hlower : ∀ᶠ z : ℝ × M in 𝓝 (tau, q), psi z.1 z.2 ≤ redLength F.S 0 p z.2 z.1 := by
    filter_upwards [hmin] with z hz
    change redLength F.S 0 p q tau - phi (tau, q) ≤ redLength F.S 0 p z.2 z.1 - phi z at hz
    dsimp [psi, c]
    linarith
  have hHJ := length_hj_lower_test_terminal F hF htau p q psi hpsi heq hlower
  have hdt : deriv (fun t => psi t q) tau = deriv (fun t => phi (t, q)) tau := by
    exact deriv_add_const c
  have hspace : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => phi (tau, y)) q :=
    hd.comp q (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hgrad : gradientFun (F.S.metric (-tau)) (psi tau) q =
      gradientFun (F.S.metric (-tau)) (fun y => phi (tau, y)) q := by
    dsimp [psi]
    rw [gradientFun_add (F.S.metric (-tau)) hspace mdifferentiableAt_const,
      gradientFun_const, add_zero]
  rw [hdt, hgrad, ← heq] at hHJ
  have hheat := trace_lower_test F hF hi htau p q phi hphi hmin
  have halgebra : ((Module.finrank ℝ E : ℝ) / 2 - redLength F.S 0 p q tau) / tau +
      2 * (redLength F.S 0 p q tau / (2 * tau)) = (Module.finrank ℝ E : ℝ) / (2 * tau) := by ring
  linarith

theorem conjugate_heat_lower_test_in_chart
    (hF : RealControl F) (hi : F.IsTypeI) {tau : ℝ} (htau : 0 < tau)
    (p a q : M) (hq : q ∈ (chartAt H a).source) (phi : ℝ × E → ℝ)
    (hphi : ContDiffAt ℝ 2 phi (tau, extChartAt I a q))
    (hmin : IsLocalMin (fun z : ℝ × E => redLength F.S 0 p ((extChartAt I a).symm z.2) z.1 - phi z)
      (tau, extChartAt I a q)) :
    0 ≤ fderiv ℝ phi (tau, extChartAt I a q) (1, 0) -
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (F.S.metric (-tau)) a i j (extChartAt I a q) *
          (fderiv ℝ (fderiv ℝ phi) (tau, extChartAt I a q) (0, chartModelBasis E i) (0, chartModelBasis E j) -
            ∑ k : Fin (Module.finrank ℝ E),
              ChartBridge.Christoffel.chartChristoffel (F.S.metric (-tau)) a i j k (extChartAt I a q) *
                fderiv ℝ phi (tau, extChartAt I a q) (0, chartModelBasis E k))) +
      (∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (F.S.metric (-tau)) a k j (extChartAt I a q) *
          fderiv ℝ phi (tau, extChartAt I a q) (0, chartModelBasis E j) *
          fderiv ℝ phi (tau, extChartAt I a q) (0, chartModelBasis E k)) -
      F.S.scalar (-tau) q + (Module.finrank ℝ E : ℝ) / (2 * tau) := by
  have hqs : q ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hq
  have hchart : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) 2
      (fun z : ℝ × M => (z.1, extChartAt I a z.2)) (tau, q) :=
    (contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_fst,
      (contMDiffAt_extChartAt' hq).comp (tau, q) (f := Prod.snd) contMDiffAt_snd⟩
  have hphiM : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
      (fun z : ℝ × M => phi (z.1, extChartAt I a z.2)) (tau, q) :=
    hphi.contMDiffAt.comp (tau, q) hchart
  have htest : IsLocalMin (fun z : ℝ × M =>
      redLength F.S 0 p z.2 z.1 - phi (z.1, extChartAt I a z.2)) (tau, q) := by
    have hsrc : ∀ᶠ z : ℝ × M in 𝓝 (tau, q), z.2 ∈ (extChartAt I a).source :=
      continuous_snd.continuousAt.eventually (by
        change (extChartAt I a).source ∈ 𝓝 q
        simpa only [extChartAt_source] using (chartAt H a).open_source.mem_nhds hq)
    filter_upwards [hchart.continuousAt.tendsto.eventually hmin, hsrc] with z hz hzs
    simpa only [(extChartAt I a).left_inv hqs, (extChartAt I a).left_inv hzs] using hz
  have hh := conjugate_heat_lower_test F hF hi htau p q
    (fun z => phi (z.1, extChartAt I a z.2)) hphiM htest
  have hd := (hphi.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt tau
    ((hasDerivAt_id tau).prodMk (hasDerivAt_const tau (extChartAt I a q)))
  have hdt : deriv (fun t => phi (t, extChartAt I a q)) tau =
      fderiv ℝ phi (tau, extChartAt I a q) (1, 0) := by
    simpa only [Function.comp_def, id_eq] using hd.deriv
  have hs := (hphi.differentiableAt (by norm_num)).hasFDerivAt.comp (extChartAt I a q)
    ((hasFDerivAt_const tau (extChartAt I a q)).prodMk (hasFDerivAt_id (extChartAt I a q)))
  have hp (v : E) : fderiv ℝ (fun y => phi (tau, y)) (extChartAt I a q) v =
      fderiv ℝ phi (tau, extChartAt I a q) (0, v) := by
    have he := congrArg (fun L : E →L[ℝ] ℝ => L v) hs.fderiv
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply] using he
  have hqi : extChartAt I a q ∈ interior (extChartAt I a).target := by
    rw [(isOpen_extChartAt_target (I := I) a).interior_eq]
    exact (extChartAt I a).map_source hqs
  have hgrad := normGradSqFun_comp_extChartAt (F.S.metric (-tau)) a
    (f := fun y => phi (tau, y)) hq hqi
  simp_rw [hp] at hgrad
  dsimp only [Function.comp_def] at hgrad
  change 0 ≤ deriv (fun t => phi (t, extChartAt I a q)) tau -
      laplacian (leviCivitaConnection (F.S.metric (-tau))) (F.S.metric (-tau))
        (fun y => phi (tau, extChartAt I a y)) q +
      normGradSqFun (F.S.metric (-tau)) (fun y => phi (tau, extChartAt I a y)) q -
      F.S.scalar (-tau) q + (Module.finrank ℝ E : ℝ) / (2 * tau) at hh
  rwa [hdt,
    laplacian_time_slice_comp_extChartAt (F.S.metric (-tau)) a hq phi hphi,
    hgrad] at hh


end AncientKRF.RealReduced
end

/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/ReducedLengthHamiltonJacobiPullback and BackwardFlowHeatTest.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for the real case use the closed ancient Ricci flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/

/-! # Viscosity tests after spatial pullback and parabolic rescaling -/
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
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N] [BoundarylessManifold I N]
  (F : AncientFlow I N) {κ b T : ℝ}
  [ConnectedSpace N] [NeZero (Module.finrank ℝ E)]

open Harnack.Height
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Multilinear.Coordinates
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]

private theorem hamiltonian_rescaled_pullback_algebra
    (c theta a b s p : ℝ) (hc : c ≠ 0) (htheta : theta ≠ 0) :
    c * (a / c + (1 / 2 : ℝ) * b - (1 / 2 : ℝ) * s + p / (2 * (c * theta))) =
      a + (1 / 2 : ℝ) * (c * b) - (c / 2) * s + p / (2 * theta) := by
  field_simp [hc, htheta]

omit [I.Boundaryless] [BoundarylessManifold I N] [ConnectedSpace N] [NeZero (Module.finrank ℝ E)] in
private theorem hamiltonian_rescaled_pullback
    (Φ : PartialDiffeomorph J I M N ∞) {x : M} (hx : x ∈ Φ.source)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ v w : TangentSpace J x,
      g.inner x v w = c⁻¹ * (F.S.metric (-(c * theta))).inner (Φ x)
        (mfderiv J I Φ x v) (mfderiv J I Φ x w))
    (phi : ℝ → M → ℝ)
    (hphi : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M => phi z.1 z.2) (theta, x)) :
    c * (deriv (fun a => phi (a / c) (Φ.symm (Φ x))) (c * theta) +
      (1 / 2 : ℝ) * normGradSqFun (F.S.metric (-(c * theta)))
        (fun y => phi ((c * theta) / c) (Φ.symm y)) (Φ x) -
      (1 / 2 : ℝ) * F.S.scalar (-(c * theta)) (Φ x) +
      phi ((c * theta) / c) (Φ.symm (Φ x)) / (2 * (c * theta))) =
    deriv (fun a => phi a x) theta + (1 / 2 : ℝ) * normGradSqFun g (phi theta) x -
      (c / 2) * F.S.scalar (-(c * theta)) (Φ x) + phi theta x / (2 * theta) := by
  have hleft (y : M) (hy : y ∈ Φ.source) : Φ.symm (Φ y) = y := Φ.left_inv' hy
  have hcancel : c * theta / c = theta := mul_div_cancel_left₀ theta hc.ne'
  have htime : DifferentiableAt ℝ (fun a => phi a x) theta :=
    (hphi.comp theta (mdifferentiableAt_id.prodMk mdifferentiableAt_const)).differentiableAt
  have hderiv : deriv (fun a => phi (a / c) x) (c * theta) =
      deriv (fun a => phi a x) theta / c := by
    have houter : HasDerivAt (fun a => phi a x) (deriv (fun a => phi a x) theta)
        (c * theta / c) := hcancel.symm ▸ htime.hasDerivAt
    simpa only [one_div, div_eq_mul_inv, Function.comp_def, id_eq, one_mul] using
      (houter.comp (c * theta) ((hasDerivAt_id (c * theta)).div_const c)).deriv
  have hspace : MDifferentiableAt J 𝓘(ℝ, ℝ) (phi theta) x :=
    hphi.comp x (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hinv := Φ.symm.mdifferentiableAt (by simp) (Φ.map_source' hx)
  have hfun : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => phi theta (Φ.symm y)) (Φ x) := by
    apply MDifferentiableAt.comp (Φ x) _ hinv
    simpa only [hleft x hx] using hspace
  have hsurj : Function.Surjective (mfderiv J I Φ x) :=
    ((Φ.isLocalDiffeomorphAt J I ∞ hx).mfderivToContinuousLinearEquiv (by simp)).surjective
  have hnorm := normGradSqFun_comp_of_pullback_inner g
    (scaleMetric c⁻¹ (inv_pos.mpr hc) (F.S.metric (-(c * theta))))
    (Φ.mdifferentiableAt (by simp) hx)
    (by intro v w; rw [scaleMetric_inner]; exact hg v w) hsurj hfun
  have heq : (fun y => phi theta (Φ.symm (Φ y))) =ᶠ[𝓝 x] phi theta := by
    filter_upwards [Φ.open_source.mem_nhds hx] with y hy
    rw [hleft y hy]
  have hgrad : gradientFun g (fun y => phi theta (Φ.symm (Φ y))) x =
      gradientFun g (phi theta) x := by
    have hval : phi theta (Φ.symm (Φ x)) = phi theta x :=
      congrArg (phi theta) (hleft x hx)
    have hmf := heq.mfderiv_eq (I := J) (I' := 𝓘(ℝ, ℝ))
    have hmv : mvfderiv J (fun y => phi theta (Φ.symm (Φ y))) x =
        mvfderiv J (phi theta) x := by
      unfold mvfderiv
      rw [hmf]
      dsimp only
      rw [hval]
      apply ContinuousLinearMap.ext
      intro v
      rfl
    exact congrArg (fun A : TangentSpace J x →L[ℝ] ℝ =>
      DifferentialGeometry.Geometry.Metric.metricSharp g x A.toLinearMap) hmv
  change g.inner x
    (gradientFun g (fun y => phi theta (Φ.symm (Φ y))) x)
    (gradientFun g (fun y => phi theta (Φ.symm (Φ y))) x) = _ at hnorm
  rw [hgrad, normGradSqFun_scaleMetric, inv_inv] at hnorm
  change normGradSqFun g (phi theta) x = _ at hnorm
  rw [hcancel, hleft x hx, hderiv, hnorm]
  exact hamiltonian_rescaled_pullback_algebra c theta _ _ _ _ hc.ne' htheta.ne'

omit [BoundarylessManifold I N] [NeZero (Module.finrank ℝ E)] in
private theorem redLength_upper_test_pullback_of_touching
    (hF : RealControl F)
    (p : N) (Φ : PartialDiffeomorph J I M N ∞) {x : M} (hx : x ∈ Φ.source)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ v w : TangentSpace J x,
      g.inner x v w = c⁻¹ * (F.S.metric (-(c * theta))).inner (Φ x)
        (mfderiv J I Φ x v) (mfderiv J I Φ x w))
    (phi : ℝ → M → ℝ)
    (hphi : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M => phi z.1 z.2) (theta, x))
    (heq : redLength F.S 0 p (Φ x) (c * theta) = phi theta x)
    (hupper : ∀ᶠ z : ℝ × M in 𝓝 (theta, x),
      redLength F.S 0 p (Φ z.2) (c * z.1) ≤ phi z.1 z.2) :
    deriv (fun a => phi a x) theta + (1 / 2 : ℝ) * normGradSqFun g (phi theta) x -
      (c / 2) * F.S.scalar (-(c * theta)) (Φ x) + phi theta x / (2 * theta) ≤ 0 := by
  let psi : ℝ → N → ℝ := fun a y => phi (a / c) (Φ.symm y)
  have hleft (y : M) (hy : y ∈ Φ.source) : Φ.symm (Φ y) = y := Φ.left_inv' hy
  have hcancel : c * theta / c = theta := mul_div_cancel_left₀ theta hc.ne'
  have hinv := Φ.symm.mdifferentiableAt (by simp) (Φ.map_source' hx)
  have hmap : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J)
      (fun z : ℝ × N => (z.1 / c, Φ.symm z.2)) (c * theta, Φ x) := by
    have hdiv : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
        (fun z : ℝ × N => z.1 / c) (c * theta, Φ x) := by
      simp only [div_eq_mul_inv]
      exact mdifferentiableAt_fst.mul mdifferentiableAt_const
    have hsnd : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) J
        (fun z : ℝ × N => Φ.symm z.2) (c * theta, Φ x) :=
      hinv.comp (c * theta, Φ x) (f := Prod.snd) mdifferentiableAt_snd
    exact hdiv.prodMk hsnd
  have hpsi : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun z : ℝ × N => psi z.1 z.2) (c * theta, Φ x) := by
    change MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      ((fun z : ℝ × M => phi z.1 z.2) ∘ (fun z : ℝ × N => (z.1 / c, Φ.symm z.2))) _
    apply MDifferentiableAt.comp (c * theta, Φ x) _ hmap
    simpa only [hcancel, hleft x hx] using hphi
  have hpsieq : redLength F.S 0 p (Φ x) (c * theta) = psi (c * theta) (Φ x) := by
    simpa only [psi, hcancel, hleft x hx] using heq
  have htend : Tendsto (fun z : ℝ × N => (z.1 / c, Φ.symm z.2))
      (𝓝 (c * theta, Φ x)) (𝓝 (theta, x)) := by
    simpa only [hcancel, hleft x hx] using hmap.continuousAt.tendsto
  have hpsile : ∀ᶠ z : ℝ × N in 𝓝 (c * theta, Φ x),
      redLength F.S 0 p z.2 z.1 ≤ psi z.1 z.2 := by
    have htarget : ∀ᶠ z : ℝ × N in 𝓝 (c * theta, Φ x), z.2 ∈ Φ.target :=
      continuous_snd.continuousAt.tendsto.eventually (Φ.open_target.mem_nhds (Φ.map_source' hx))
    filter_upwards [htend.eventually hupper, htarget] with z hz hzt
    have hright : Φ (Φ.symm z.2) = z.2 := Φ.right_inv' hzt
    simpa only [hright, mul_div_cancel₀ z.1 hc.ne'] using hz
  have h := length_hj_upper_test_terminal F hF
    (mul_pos hc htheta) p (Φ x) psi hpsi hpsieq hpsile
  have hm := mul_nonpos_of_nonneg_of_nonpos hc.le h
  change c * (deriv (fun a => phi (a / c) (Φ.symm (Φ x))) (c * theta) +
    (1 / 2 : ℝ) * normGradSqFun (F.S.metric (-(c * theta)))
      (fun y => phi ((c * theta) / c) (Φ.symm y)) (Φ x) -
    (1 / 2 : ℝ) * F.S.scalar (-(c * theta)) (Φ x) +
    phi ((c * theta) / c) (Φ.symm (Φ x)) / (2 * (c * theta))) ≤ 0 at hm
  rwa [hamiltonian_rescaled_pullback F Φ hx hc htheta g hg phi hphi] at hm

private theorem redLength_lower_test_pullback_of_touching
    (hF : RealControl F)
    (p : N) (Φ : PartialDiffeomorph J I M N ∞) {x : M} (hx : x ∈ Φ.source)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ v w : TangentSpace J x,
      g.inner x v w = c⁻¹ * (F.S.metric (-(c * theta))).inner (Φ x)
        (mfderiv J I Φ x v) (mfderiv J I Φ x w))
    (phi : ℝ → M → ℝ)
    (hphi : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M => phi z.1 z.2) (theta, x))
    (heq : redLength F.S 0 p (Φ x) (c * theta) = phi theta x)
    (hlower : ∀ᶠ z : ℝ × M in 𝓝 (theta, x),
      phi z.1 z.2 ≤ redLength F.S 0 p (Φ z.2) (c * z.1)) :
    0 ≤ deriv (fun a => phi a x) theta + (1 / 2 : ℝ) * normGradSqFun g (phi theta) x -
      (c / 2) * F.S.scalar (-(c * theta)) (Φ x) + phi theta x / (2 * theta) := by
  let psi : ℝ → N → ℝ := fun a y => phi (a / c) (Φ.symm y)
  have hleft (y : M) (hy : y ∈ Φ.source) : Φ.symm (Φ y) = y := Φ.left_inv' hy
  have hcancel : c * theta / c = theta := mul_div_cancel_left₀ theta hc.ne'
  have hinv := Φ.symm.mdifferentiableAt (by simp) (Φ.map_source' hx)
  have hmap : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J)
      (fun z : ℝ × N => (z.1 / c, Φ.symm z.2)) (c * theta, Φ x) := by
    have hdiv : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
        (fun z : ℝ × N => z.1 / c) (c * theta, Φ x) := by
      simp only [div_eq_mul_inv]
      exact mdifferentiableAt_fst.mul mdifferentiableAt_const
    have hsnd : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) J
        (fun z : ℝ × N => Φ.symm z.2) (c * theta, Φ x) :=
      hinv.comp (c * theta, Φ x) (f := Prod.snd) mdifferentiableAt_snd
    exact hdiv.prodMk hsnd
  have hpsi : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun z : ℝ × N => psi z.1 z.2) (c * theta, Φ x) := by
    change MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      ((fun z : ℝ × M => phi z.1 z.2) ∘ (fun z : ℝ × N => (z.1 / c, Φ.symm z.2))) _
    apply MDifferentiableAt.comp (c * theta, Φ x) _ hmap
    simpa only [hcancel, hleft x hx] using hphi
  have hpsieq : redLength F.S 0 p (Φ x) (c * theta) = psi (c * theta) (Φ x) := by
    simpa only [psi, hcancel, hleft x hx] using heq
  have htend : Tendsto (fun z : ℝ × N => (z.1 / c, Φ.symm z.2))
      (𝓝 (c * theta, Φ x)) (𝓝 (theta, x)) := by
    simpa only [hcancel, hleft x hx] using hmap.continuousAt.tendsto
  have hpsige : ∀ᶠ z : ℝ × N in 𝓝 (c * theta, Φ x),
      psi z.1 z.2 ≤ redLength F.S 0 p z.2 z.1 := by
    have htarget : ∀ᶠ z : ℝ × N in 𝓝 (c * theta, Φ x), z.2 ∈ Φ.target :=
      continuous_snd.continuousAt.tendsto.eventually (Φ.open_target.mem_nhds (Φ.map_source' hx))
    filter_upwards [htend.eventually hlower, htarget] with z hz hzt
    have hright : Φ (Φ.symm z.2) = z.2 := Φ.right_inv' hzt
    simpa only [hright, mul_div_cancel₀ z.1 hc.ne'] using hz
  have h := length_hj_lower_test_terminal F hF
    (mul_pos hc htheta) p (Φ x) psi hpsi hpsieq hpsige
  have hm := mul_nonneg hc.le h
  change 0 ≤ c * (deriv (fun a => phi (a / c) (Φ.symm (Φ x))) (c * theta) +
    (1 / 2 : ℝ) * normGradSqFun (F.S.metric (-(c * theta)))
      (fun y => phi ((c * theta) / c) (Φ.symm y)) (Φ x) -
    (1 / 2 : ℝ) * F.S.scalar (-(c * theta)) (Φ x) +
    phi ((c * theta) / c) (Φ.symm (Φ x)) / (2 * (c * theta))) at hm
  rwa [hamiltonian_rescaled_pullback F Φ hx hc htheta g hg phi hphi] at hm

omit [BoundarylessManifold I N] [NeZero (Module.finrank ℝ E)] in
theorem length_hj_upper_test_pullback
    (hF : RealControl F)
    (p : N) (Φ : PartialDiffeomorph J I M N ∞) {x : M} (hx : x ∈ Φ.source)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ v w : TangentSpace J x,
      g.inner x v w = c⁻¹ * (F.S.metric (-(c * theta))).inner (Φ x)
        (mfderiv J I Φ x v) (mfderiv J I Φ x w))
    (phi : ℝ → M → ℝ)
    (hphi : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M => phi z.1 z.2) (theta, x))
    (hmax : IsLocalMax (fun z : ℝ × M =>
      redLength F.S 0 p (Φ z.2) (c * z.1) - phi z.1 z.2) (theta, x)) :
    deriv (fun a => phi a x) theta + (1 / 2 : ℝ) * normGradSqFun g (phi theta) x -
      (c / 2) * F.S.scalar (-(c * theta)) (Φ x) +
      redLength F.S 0 p (Φ x) (c * theta) / (2 * theta) ≤ 0 := by
  let d := redLength F.S 0 p (Φ x) (c * theta) - phi theta x
  let psi : ℝ → M → ℝ := fun a y => phi a y + d
  have hpsi : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M => psi z.1 z.2) (theta, x) := hphi.add mdifferentiableAt_const
  have heq : redLength F.S 0 p (Φ x) (c * theta) = psi theta x := by
    dsimp only [psi, d]
    ring
  have hupper : ∀ᶠ z : ℝ × M in 𝓝 (theta, x),
      redLength F.S 0 p (Φ z.2) (c * z.1) ≤ psi z.1 z.2 := by
    filter_upwards [hmax] with z hz
    change redLength F.S 0 p (Φ z.2) (c * z.1) - phi z.1 z.2 ≤
      redLength F.S 0 p (Φ x) (c * theta) - phi theta x at hz
    dsimp only [psi, d]
    linarith
  have h := redLength_upper_test_pullback_of_touching F hF p Φ hx hc htheta g hg
    psi hpsi heq hupper
  have hspace : MDifferentiableAt J 𝓘(ℝ, ℝ) (phi theta) x :=
    hphi.comp x (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hgrad : gradientFun g (psi theta) x = gradientFun g (phi theta) x := by
    change gradientFun g (fun y => phi theta y + d) x = _
    rw [gradientFun_add g hspace mdifferentiableAt_const, gradientFun_const, add_zero]
  have hnorm : normGradSqFun g (psi theta) x = normGradSqFun g (phi theta) x := by
    change g.inner x (gradientFun g (psi theta) x) (gradientFun g (psi theta) x) = _
    rw [hgrad]
    rfl
  rw [hnorm, ← heq] at h
  simpa only [psi, deriv_add_const] using h

theorem length_hj_lower_test_pullback
    (hF : RealControl F)
    (p : N) (Φ : PartialDiffeomorph J I M N ∞) {x : M} (hx : x ∈ Φ.source)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ v w : TangentSpace J x,
      g.inner x v w = c⁻¹ * (F.S.metric (-(c * theta))).inner (Φ x)
        (mfderiv J I Φ x v) (mfderiv J I Φ x w))
    (phi : ℝ → M → ℝ)
    (hphi : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M => phi z.1 z.2) (theta, x))
    (hmin : IsLocalMin (fun z : ℝ × M =>
      redLength F.S 0 p (Φ z.2) (c * z.1) - phi z.1 z.2) (theta, x)) :
    0 ≤ deriv (fun a => phi a x) theta + (1 / 2 : ℝ) * normGradSqFun g (phi theta) x -
      (c / 2) * F.S.scalar (-(c * theta)) (Φ x) +
      redLength F.S 0 p (Φ x) (c * theta) / (2 * theta) := by
  let d := redLength F.S 0 p (Φ x) (c * theta) - phi theta x
  let psi : ℝ → M → ℝ := fun a y => phi a y + d
  have hpsi : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M => psi z.1 z.2) (theta, x) := hphi.add mdifferentiableAt_const
  have heq : redLength F.S 0 p (Φ x) (c * theta) = psi theta x := by
    dsimp only [psi, d]
    ring
  have hlower : ∀ᶠ z : ℝ × M in 𝓝 (theta, x),
      psi z.1 z.2 ≤ redLength F.S 0 p (Φ z.2) (c * z.1) := by
    filter_upwards [hmin] with z hz
    change redLength F.S 0 p (Φ x) (c * theta) - phi theta x ≤
      redLength F.S 0 p (Φ z.2) (c * z.1) - phi z.1 z.2 at hz
    dsimp only [psi, d]
    linarith
  have h := redLength_lower_test_pullback_of_touching F hF p Φ hx hc htheta g hg
    psi hpsi heq hlower
  have hspace : MDifferentiableAt J 𝓘(ℝ, ℝ) (phi theta) x :=
    hphi.comp x (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hgrad : gradientFun g (psi theta) x = gradientFun g (phi theta) x := by
    change gradientFun g (fun y => phi theta y + d) x = _
    rw [gradientFun_add g hspace mdifferentiableAt_const, gradientFun_const, add_zero]
  have hnorm : normGradSqFun g (psi theta) x = normGradSqFun g (phi theta) x := by
    change g.inner x (gradientFun g (psi theta) x) (gradientFun g (psi theta) x) = _
    rw [hgrad]
    rfl
  rw [hnorm, ← heq] at h
  simpa only [psi, deriv_add_const] using h

omit [BoundarylessManifold I N] [NeZero (Module.finrank ℝ E)] in
theorem length_hj_upper_test_of_local_pullback_metric
    [J.Boundaryless] [T2Space M]
    (hF : RealControl F)
    (p : N) (Φ : PartialDiffeomorph J I M N ∞)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) ⊆ Φ.source) {x : M} (hx : x ∈ U)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace J y,
      g.inner y v w = c⁻¹ * (F.S.metric (-(c * theta))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w))
    (phi : ℝ → M → ℝ)
    (hphi : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M => phi z.1 z.2) (theta, x))
    (htest : IsLocalMax (fun z : ℝ × M =>
      redLength F.S 0 p (Φ z.2) (c * z.1) - phi z.1 z.2) (theta, x)) :
    deriv (fun a => phi a x) theta + (1 / 2 : ℝ) * normGradSqFun g (phi theta) x -
      (1 / 2 : ℝ) * metricScalarAt g x +
      redLength F.S 0 p (Φ x) (c * theta) / (2 * theta) ≤ 0 := by
  have hscalar : metricScalarAt g x = c * F.S.scalar (-(c * theta)) (Φ x) := by
    have h := metricScalarAt_eq_of_partialDiffeomorph_inner g
      (scaleMetric c⁻¹ (inv_pos.mpr hc) (F.S.metric (-(c * theta)))) Φ U hU
      (by intro y hy v w; rw [scaleMetric_inner]; exact hg y hy v w) hx
    simpa only [metricScalarAt_scaleMetric, inv_inv, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar] using h
  have h := length_hj_upper_test_pullback
    F hF p Φ (hU hx) hc htheta g (hg x hx) phi hphi htest
  rw [hscalar]
  nlinarith

theorem length_hj_lower_test_of_local_pullback_metric
    [J.Boundaryless] [T2Space M]
    (hF : RealControl F)
    (p : N) (Φ : PartialDiffeomorph J I M N ∞)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) ⊆ Φ.source) {x : M} (hx : x ∈ U)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace J y,
      g.inner y v w = c⁻¹ * (F.S.metric (-(c * theta))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w))
    (phi : ℝ → M → ℝ)
    (hphi : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M => phi z.1 z.2) (theta, x))
    (htest : IsLocalMin (fun z : ℝ × M =>
      redLength F.S 0 p (Φ z.2) (c * z.1) - phi z.1 z.2) (theta, x)) :
    0 ≤ deriv (fun a => phi a x) theta + (1 / 2 : ℝ) * normGradSqFun g (phi theta) x -
      (1 / 2 : ℝ) * metricScalarAt g x +
      redLength F.S 0 p (Φ x) (c * theta) / (2 * theta) := by
  have hscalar : metricScalarAt g x = c * F.S.scalar (-(c * theta)) (Φ x) := by
    have h := metricScalarAt_eq_of_partialDiffeomorph_inner g
      (scaleMetric c⁻¹ (inv_pos.mpr hc) (F.S.metric (-(c * theta)))) Φ U hU
      (by intro y hy v w; rw [scaleMetric_inner]; exact hg y hy v w) hx
    simpa only [metricScalarAt_scaleMetric, inv_inv, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar] using h
  have h := length_hj_lower_test_pullback
    F hF p Φ (hU hx) hc htheta g (hg x hx) phi hphi htest
  rw [hscalar]
  nlinarith


variable [T2Space M]

theorem trace_lower_test_pullback
    (hF : RealControl F) (hi : F.IsTypeI)
    (p : N) (Φ : PartialDiffeomorph J I M N ∞) {x : M} (hx : x ∈ Φ.source)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace J y,
      g.inner y v w = c⁻¹ * (F.S.metric (-(c * theta))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w))
    (phi : ℝ × M → ℝ)
    (hphi : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) 2 phi (theta, x))
    (hmin : IsLocalMin (fun z : ℝ × M =>
      redLength F.S 0 p (Φ z.2) (c * z.1) - phi z) (theta, x)) :
    deriv (fun t => phi (t, x)) theta + laplacian (leviCivitaConnection g) g (fun y => phi (theta, y)) x ≤
      ((Module.finrank ℝ E' : ℝ) / 2 - redLength F.S 0 p (Φ x) (c * theta)) / theta := by
  let psi : ℝ × N → ℝ := fun z => phi (z.1 / c, Φ.symm z.2)
  have hleft : Φ.symm (Φ x) = x := Φ.left_inv' hx
  have hcancel : c * theta / c = theta := mul_div_cancel_left₀ theta hc.ne'
  have hinv : ContMDiffAt I J 2 Φ.symm (Φ x) :=
    (Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source' hx))).of_le (by decide)
  have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) 2
      (fun z : ℝ × N => (z.1 / c, Φ.symm z.2)) (c * theta, Φ x) := by
    have hdiv : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun z : ℝ × N => z.1 / c) (c * theta, Φ x) := by
      simp only [div_eq_mul_inv]
      exact contMDiffAt_fst.mul contMDiffAt_const
    exact hdiv.prodMk (hinv.comp (c * theta, Φ x) contMDiffAt_snd)
  have hpsi : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 psi (c * theta, Φ x) := by
    apply ContMDiffAt.comp (c * theta, Φ x) _ hmap
    simpa only [hcancel, hleft] using hphi
  have htend : Tendsto (fun z : ℝ × N => (z.1 / c, Φ.symm z.2))
      (𝓝 (c * theta, Φ x)) (𝓝 (theta, x)) := by
    simpa only [hcancel, hleft] using hmap.continuousAt.tendsto
  have hcontact : IsLocalMin (fun z : ℝ × N => redLength F.S 0 p z.2 z.1 - psi z)
      (c * theta, Φ x) := by
    have htarget : ∀ᶠ z : ℝ × N in 𝓝 (c * theta, Φ x), z.2 ∈ Φ.target :=
      continuous_snd.continuousAt.tendsto.eventually (Φ.open_target.mem_nhds (Φ.map_source' hx))
    filter_upwards [htend.eventually hmin, htarget] with z hz hzt
    have hright : Φ (Φ.symm z.2) = z.2 := Φ.right_inv' hzt
    change redLength F.S 0 p (Φ x) (c * theta) - phi (theta, x) ≤
      redLength F.S 0 p (Φ (Φ.symm z.2)) (c * (z.1 / c)) - phi (z.1 / c, Φ.symm z.2) at hz
    change redLength F.S 0 p (Φ x) (c * theta) - psi (c * theta, Φ x) ≤
      redLength F.S 0 p z.2 z.1 - psi z
    simpa only [psi, hcancel, hleft, hright, mul_div_cancel₀ _ hc.ne'] using hz
  have ht : DifferentiableAt ℝ (fun t => phi (t, x)) theta :=
    (hphi.comp theta (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by norm_num) |>.differentiableAt
  have hdt : deriv (fun t => psi (t, Φ x)) (c * theta) = deriv (fun t => phi (t, x)) theta / c := by
    have hout : HasDerivAt (fun t => phi (t, x)) (deriv (fun t => phi (t, x)) theta) (c * theta / c) :=
      hcancel.symm ▸ ht.hasDerivAt
    simpa only [psi, hleft, Function.comp_def, id_eq, one_div, div_eq_mul_inv, one_mul] using
      (hout.comp (c * theta) ((hasDerivAt_id (c * theta)).div_const c)).deriv
  have hs : ContMDiffAt J 𝓘(ℝ, ℝ) 2 (fun y => phi (theta, y)) x :=
    hphi.comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have hg' : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace J y,
      g.inner y v w = (scaleMetric c⁻¹ (inv_pos.mpr hc) (F.S.metric (-(c * theta)))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w) := by
    filter_upwards [hg] with y hy
    intro v w
    rw [scaleMetric_inner]
    exact hy v w
  have hlap := laplacian_comp_symm_eq_of_partialDiffeomorph_inner g
    (scaleMetric c⁻¹ (inv_pos.mpr hc) (F.S.metric (-(c * theta)))) Φ (x := x) hx hg' hs
  have hspace : ContMDiffAt I 𝓘(ℝ, ℝ) 2 ((fun y => phi (theta, y)) ∘ Φ.symm) (Φ x) := by
    apply ContMDiffAt.comp (Φ x) _ hinv
    simpa only [hleft] using hs
  have hgrad := (gradientFun_contMDiffAt_one (F.S.metric (-(c * theta))) hspace).mdifferentiableAt (by norm_num)
  change laplacian (leviCivitaConnection (scaleMetric c⁻¹ (inv_pos.mpr hc) (F.S.metric (-(c * theta)))))
    (scaleMetric c⁻¹ (inv_pos.mpr hc) (F.S.metric (-(c * theta)))) _ _ = _ at hlap
  rw [lcConn_scaleMetric, laplacian_scaleMetric _ _ _ _ hgrad, inv_inv] at hlap
  have hn : Module.finrank ℝ E' = Module.finrank ℝ E :=
    ((Φ.isLocalDiffeomorphAt J I ∞ hx).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq
  have hh := trace_lower_test F hF hi (mul_pos hc htheta) p (Φ x) psi hpsi hcontact
  have hm := mul_le_mul_of_nonneg_left hh hc.le
  rw [hdt] at hm
  simp only [psi, hcancel] at hm
  have hscale : c * (((Module.finrank ℝ E : ℝ) / 2 - redLength F.S 0 p (Φ x) (c * theta)) / (c * theta)) =
      ((Module.finrank ℝ E : ℝ) / 2 - redLength F.S 0 p (Φ x) (c * theta)) / theta := by field_simp
  rw [mul_add, mul_div_cancel₀ _ hc.ne', hscale] at hm
  rw [hn]
  exact hlap ▸ hm


theorem conjugate_heat_lower_test_pullback
    (hF : RealControl F) (hi : F.IsTypeI)
    (p : N) (Φ : PartialDiffeomorph J I M N ∞) {x : M} (hx : x ∈ Φ.source)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace J y,
      g.inner y v w = c⁻¹ * (F.S.metric (-(c * theta))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w))
    (phi : ℝ × M → ℝ)
    (hphi : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) 2 phi (theta, x))
    (hmin : IsLocalMin (fun z : ℝ × M =>
      redLength F.S 0 p (Φ z.2) (c * z.1) - phi z) (theta, x)) :
    0 ≤ deriv (fun t => phi (t, x)) theta - laplacian (leviCivitaConnection g) g (fun y => phi (theta, y)) x +
      normGradSqFun g (fun y => phi (theta, y)) x - c * F.S.scalar (-(c * theta)) (Φ x) +
      (Module.finrank ℝ E' : ℝ) / (2 * theta) := by
  have hheat := trace_lower_test_pullback F hF hi p Φ hx hc htheta g hg phi hphi hmin
  have hHJ := length_hj_lower_test_pullback F hF p Φ hx hc htheta g hg.self_of_nhds
    (fun t y => phi (t, y)) (hphi.mdifferentiableAt (by norm_num)) hmin
  have halgebra : ((Module.finrank ℝ E' : ℝ) / 2 - redLength F.S 0 p (Φ x) (c * theta)) / theta +
      2 * (redLength F.S 0 p (Φ x) (c * theta) / (2 * theta)) =
      (Module.finrank ℝ E' : ℝ) / (2 * theta) := by ring
  nlinarith

end AncientKRF.RealReduced
end
