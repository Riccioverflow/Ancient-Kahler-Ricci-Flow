import FullKRF.RealCost
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientMinimizerInterior

/-! # Minimizing curves for real ancient flows
Adapted from H03-continue KRFShrinker.{Minimizer}.
-/

/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/AncientMinimizerInterior.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for the real case use the closed ancient Ricci flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/

/-! # Existence of a minimizing C¹ curve for a terminal pole

Compactness is obtained directly from H03 prefix energy and the complete
terminal metric. The variational regularity theorem only needs the solution
on the closed carrier and its interior.
-/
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
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

theorem terminal_minimizing_sequence
    (hF : RealControl F)
    (x y : M) {tau : ℝ} (htau : 0 < tau) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
    ∃ (beta : ℕ → ℝ → M) (gamma : ℝ → M) (K : Set M),
      (∀ n, ContMDiff 𝓘(ℝ, ℝ) I 1 (beta n)) ∧
      (∀ n, beta n 0 = x) ∧ (∀ n, beta n (Real.sqrt tau) = y) ∧
      Antitone (fun n => lRegularizedAction F.S 0 (beta n) 0 (Real.sqrt tau)) ∧
      Tendsto (fun n => lRegularizedAction F.S 0 (beta n) 0 (Real.sqrt tau)) atTop
        (𝓝 (lCost F.S 0 x y tau)) ∧
      Continuous gamma ∧ gamma 0 = x ∧ gamma (Real.sqrt tau) = y ∧
      IsCompact K ∧ (∀ n, beta n '' Icc 0 (Real.sqrt tau) ⊆ K) ∧
      gamma '' Icc 0 (Real.sqrt tau) ⊆ K ∧
      TendstoUniformly (fun n (s : Icc 0 (Real.sqrt tau)) => beta n s.1)
        (fun s => gamma s.1) atTop := by
  classical
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  let costs : Set ℝ := {r | ∃ alpha : ℝ → M,
    ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧ alpha 0 = x ∧ alpha (Real.sqrt tau) = y ∧
      lLength F.S 0 (squareRootReparametrization alpha) 0 tau = r}
  obtain ⟨alpha0, halpha0, h0a, h0b, _⟩ :=
    exists_lRegularizedAction_lt_of_lCost_lt_of_preconnected F.S 0 x y tau htau
      (lCost F.S 0 x y tau + 1) (by linarith)
  have hcosts : costs.Nonempty :=
    ⟨_, alpha0, halpha0, h0a, h0b, rfl⟩
  have hscalar : ∀ s ∈ Icc 0 tau, ∀ z : M, 0 ≤ F.S.scalar (0 - s) z := by
    exact fun s hs z => (hF.scalar (sub_nonpos.mpr hs.1) z)
  have hcosts_bdd : BddBelow costs := by
    refine ⟨0, ?_⟩
    rintro r ⟨alpha, _, _, _, rfl⟩
    exact lLength_nonneg_of_scalar_nonneg F.S 0 htau.le hscalar _
  obtain ⟨v, hvanti, hvlim, hv⟩ := exists_seq_tendsto_sInf hcosts hcosts_bdd
  choose alpha halpha hstart hend hval using fun n => hv n
  have haction (n : ℕ) : lRegularizedAction F.S 0 (alpha n) 0 (Real.sqrt tau) = v n := by
    rw [← lLength_squareRootReparametrization_eq_lRegularizedAction F.S 0 (alpha n) tau htau.le]
    exact hval n
  have hbound (n : ℕ) : lRegularizedAction F.S 0 (alpha n) 0 (Real.sqrt tau) ≤ v 0 := by
    rw [haction]
    exact hvanti (Nat.zero_le n)
  let r := Real.sqrt tau
  have hr : 0 ≤ r := Real.sqrt_nonneg tau
  let R := Real.sqrt (r * (2 * v 0))
  let K := riemannianClosedBallOf (F.S.metric 0) x R
  have hK : IsCompact K := (F.complete 0 le_rfl).closedEBall_isCompact x R
  have hKrange (n : ℕ) : alpha n '' Icc 0 r ⊆ K := by
    rintro _ ⟨s,hs,rfl⟩
    have he := prefix_radius hF le_rfl (halpha n) hs.1 hs.2
    rw [hstart n] at he
    have hn := action_nonneg hF le_rfl (alpha n) hr
    have hh := Real.sqrt_le_sqrt (he.trans
      (mul_le_mul hs.2 (mul_le_mul_of_nonneg_left (hbound n) (by norm_num))
        (mul_nonneg (by norm_num) hn) hr))
    rw [Real.sqrt_sq (show 0 ≤ radius F.S x 0 (alpha n s) from ENNReal.toReal_nonneg)] at hh
    exact (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top _ _ _) (Real.sqrt_nonneg _)).mpr hh
  have henergy (n : ℕ) : curveEnergy (F.S.metric 0) (alpha n) 0 r ≤ 2 * v 0 :=
    (prefix_energy hF le_rfl (halpha n) hr le_rfl).trans
      (mul_le_mul_of_nonneg_left (hbound n) (by norm_num))
  obtain ⟨phi, g, hphi, hconv⟩ :=
    exists_strictMono_tendstoUniformly_of_curveEnergy_le (I := I) (F.S.metric 0) 0 r
      (2*v 0) alpha (fun n => (halpha n).contMDiffOn) henergy K hK
      (fun n s => hKrange n ⟨s.1,s.2,rfl⟩)
  have hKalpha := fun n => hKrange (phi n)
  have hKg (s : Icc 0 r) : g s ∈ K :=
    hK.isClosed.mem_of_tendsto (hconv.tendsto_at s)
      (Eventually.of_forall fun n => hKalpha n ⟨s.1,s.2,rfl⟩)
  have hga : g ⟨0,le_rfl,hr⟩ = x := by
    have hx := hconv.tendsto_at (⟨0,le_rfl,hr⟩ : Icc 0 r)
    simpa only [hstart] using tendsto_nhds_unique hx
      (show Tendsto (fun n => alpha (phi n) 0) atTop (𝓝 x) by
        simpa only [hstart] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)))
  have hgb : g ⟨r,hr,le_rfl⟩ = y := by
    apply tendsto_nhds_unique (hconv.tendsto_at (⟨r,hr,le_rfl⟩ : Icc 0 r))
    simpa only [r,hend] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => y) atTop (𝓝 y))
  let gamma : ℝ → M := IccExtend (Real.sqrt_nonneg tau) g
  have hgamma : Continuous gamma := g.continuous.comp continuous_projIcc
  have heq (s : Icc 0 (Real.sqrt tau)) : gamma s.1 = g s :=
    IccExtend_of_mem (Real.sqrt_nonneg tau) g s.2
  have hga' : gamma 0 = x := (heq ⟨0, le_rfl, Real.sqrt_nonneg tau⟩).trans hga
  have hgb' : gamma (Real.sqrt tau) = y :=
    (heq ⟨Real.sqrt tau, Real.sqrt_nonneg tau, le_rfl⟩).trans hgb
  refine ⟨fun n => alpha (phi n), gamma, K, (fun n => halpha (phi n)),
    (fun n => hstart (phi n)), (fun n => hend (phi n)), ?_, ?_, hgamma,
    hga', hgb', hK, hKalpha, ?_, ?_⟩
  · intro n m hnm
    simpa only [haction] using hvanti (hphi.monotone hnm)
  · have h := hvlim.comp hphi.tendsto_atTop
    change Tendsto (fun n => lRegularizedAction F.S 0 (alpha (phi n)) 0 (Real.sqrt tau))
      atTop (𝓝 (sInf costs))
    rw [show (fun n => lRegularizedAction F.S 0 (alpha (phi n)) 0 (Real.sqrt tau)) =
      (fun n => v (phi n)) by
        funext n
        exact haction (phi n)]
    exact h
  · rintro z ⟨s, hs, rfl⟩
    rw [heq ⟨s, hs⟩]
    exact hKg ⟨s, hs⟩
  · convert hconv using 1
    funext s
    exact heq s

theorem terminal_h1_minimizer
    (hF : RealControl F)
    (x y : M) {tau : ℝ} (htau : 0 < tau) :
    ∃ (gamma : ℝ → M) (m : ℕ) (t : Fin (m + 1) → ℝ) (p : Fin m → M)
      (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i)),
      Continuous gamma ∧ gamma 0 = x ∧ gamma (Real.sqrt tau) = y ∧
      Monotone t ∧ t 0 = 0 ∧ t (Fin.last m) = Real.sqrt tau ∧
      (∀ i, MapsTo gamma (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source) ∧
      (∀ i, EqOn (u i).toFun
        (fun r => extChartAt I (p i) (gamma (t i.castSucc + r)))
        (Icc (0 : ℝ) (partitionIntervalLength t i))) ∧
      IntervalIntegrable (lRegularizedLagrangian F.S 0 gamma) volume 0 (Real.sqrt tau) ∧
      lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) = lCost F.S 0 x y tau ∧
      ∀ delta : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
        delta 0 = x → delta (Real.sqrt tau) = y →
        lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) ≤
          lRegularizedAction F.S 0 delta 0 (Real.sqrt tau) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  obtain ⟨beta, gamma, K, hbeta, hstart, hend, hanti, hlim, hgamma, hga, hgb,
    hK, hKbeta, _hKgamma, hconv⟩ :=
    terminal_minimizing_sequence F hF x y htau
  have hcarrier : ∀ s ∈ Icc 0 (Real.sqrt tau), 0 - s ^ 2 ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := by
    intro s hs
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic, zero_sub] using neg_nonpos.mpr (sq_nonneg s)
  have hscalar : ∀ s ∈ Icc 0 (Real.sqrt tau), ∀ z : M, 0 ≤ F.S.scalar (0 - s ^ 2) z := by
    exact fun s hs z => (hF.scalar (hcarrier s hs) z)
  have hbound (n : ℕ) : lRegularizedAction F.S 0 (beta n) 0 (Real.sqrt tau) ≤
      lRegularizedAction F.S 0 (beta 0) 0 (Real.sqrt tau) := hanti (Nat.zero_le n)
  obtain ⟨m, t, p, u, htmono, ht0, htlast, hsrc, hrep, hint, chi, hchi, hlsc⟩ :=
    exists_chartH1_representation_of_tendstoUniformly_of_lRegularizedAction_le_on_carrier
      F.S F.onPast.smoothMetric ⟨F.onPast.scalarCont⟩
      0 0 (Real.sqrt tau) (lRegularizedAction F.S 0 (beta 0) 0 (Real.sqrt tau))
      (Real.sqrt_nonneg tau) beta (fun n => (hbeta n).contMDiffOn)
      K hK (fun n s hs => hKbeta n ⟨s, hs, rfl⟩) hbound gamma hconv hcarrier
  have hupper : lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) ≤ lCost F.S 0 x y tau := by
    have hsub := hlim.comp hchi.tendsto_atTop
    exact hlsc.trans_eq hsub.liminf_eq
  have hlower : lCost F.S 0 x y tau ≤ lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) := by
    rw [lCost_eq_regularity F.S 0 x y tau htau.le, ← hga, ← hgb]
    exact lRegularizedCostC1_le_action_of_chartH1_of_carrier F.S
      F.onPast.smoothMetric ⟨F.onPast.scalarCont⟩ 0 0 (Real.sqrt tau)
      t htmono ht0 htlast p gamma u hsrc hrep hcarrier hscalar
  have heq := le_antisymm hupper hlower
  refine ⟨gamma, m, t, p, u, hgamma, hga, hgb, htmono, ht0, htlast,
    hsrc, hrep, hint, heq, ?_⟩
  intro delta hdelta hda hdb
  rw [heq, lCost_eq_regularity F.S 0 x y tau htau.le]
  apply lRegularizedCostC1_le_bdd F.S 0 0 (Real.sqrt tau) x y _ delta hdelta hda hdb
  refine ⟨0, ?_⟩
  rintro r ⟨alpha, _, _, _, rfl⟩
  apply intervalIntegral.integral_nonneg (Real.sqrt_nonneg tau)
  intro s hs
  change 0 ≤ (1 / 2 : ℝ) * (F.S.metric (0 - s ^ 2)).inner (alpha s)
    (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) +
    2 * s ^ 2 * F.S.scalar (0 - s ^ 2) (alpha s)
  exact add_nonneg (mul_nonneg (by norm_num) (lRegularizedSpeedSq_nonneg F.S 0 alpha s))
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) (hscalar s hs (alpha s)))

theorem terminal_minimizer (hF : RealControl F) (x y : M) {tau : ℝ} (htau : 0 < tau) :
    ∃ alpha : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧ alpha 0 = x ∧ alpha (Real.sqrt tau) = y ∧
      lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) = lCost F.S 0 x y tau := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  obtain ⟨gamma, m, t, p, u, hgamma, hga, hgb, ht, ht0, htl, hsrc, hrep,
    hint, heq, hmin⟩ := terminal_h1_minimizer F hF x y htau
  have hmin' : ∀ delta : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
      delta 0 = gamma 0 → delta (Real.sqrt tau) = gamma (Real.sqrt tau) →
      lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) ≤
        lRegularizedAction F.S 0 delta 0 (Real.sqrt tau) := by
    intro delta hd hda hdb
    exact hmin delta hd (hda.trans hga) (hdb.trans hgb)
  have hc1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Icc 0 (Real.sqrt tau)) := by
    apply lMinCurve_c1_of_spatial_derivatives F.S F.onPast 0 0 (Real.sqrt tau)
      (Real.sqrt_pos.mpr htau) t ht ht0 htl p gamma hgamma u hsrc hrep
      (Iic 0) (Subset.rfl : Iic (0 : ℝ) ⊆ Iic 0)
      ?_ ?_ ?_ ?_ hmin'
    · intro r hr
      simpa only [zero_sub, mem_Iic] using neg_nonpos.mpr (sq_nonneg r)
    · intro r hr
      change 0 - r ^ 2 < 0
      rw [zero_sub]
      exact neg_neg_of_pos (sq_pos_of_pos hr.1)
    · intro q
      exact (solution_chartGramOp_spatial_fderiv_continuousOn_carrier F.S F.onPast
        rfl rfl q).mono
        (fun _ hz => ⟨hz.1, interior_subset hz.2⟩)
    · intro q
      exact (solution_chartScalar_fderiv_continuousOn_carrier F.S F.onPast
        rfl rfl q).mono
        (fun _ hz => ⟨hz.1, interior_subset hz.2⟩)
  obtain ⟨alpha, halpha, heqOn⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_extension_Icc (k := 1) hc1
  have hact : lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
      lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) := by
    apply lRegularizedAction_congr F.S 0
    intro s hs
    rw [uIoo_of_le (Real.sqrt_nonneg tau)] at hs
    exact heqOn ⟨hs.1.le, hs.2.le⟩
  exact ⟨alpha,halpha,(heqOn ⟨le_rfl,Real.sqrt_nonneg tau⟩).trans hga,
    (heqOn ⟨Real.sqrt_nonneg tau,le_rfl⟩).trans hgb,hact.trans heq⟩

end AncientKRF.RealReduced
end
