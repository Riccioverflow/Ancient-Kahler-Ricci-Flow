/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/ReducedLengthHeatTest.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for H03: use the closed ancient Kähler flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/
import KRFShrinker.Trace
import KRFShrinker.HamiltonJacobi

/-! # Conjugate heat inequality in the test-function sense at pole zero -/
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
  (F : AncientFlow I M) {J : TangentJ I M} {κ b T : ℝ}
  [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]

open Harnack.Height
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Multilinear.Coordinates

theorem conjugate_heat_lower_test
    (hF : F.KappaSolution J κ) (hi : F.IsTypeI) {tau : ℝ} (htau : 0 < tau)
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
    (hF : F.KappaSolution J κ) (hi : F.IsTypeI) {tau : ℝ} (htau : 0 < tau)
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


end AncientKRF.Reduced
end
