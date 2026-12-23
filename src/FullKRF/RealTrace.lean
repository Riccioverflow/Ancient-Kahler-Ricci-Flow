import FullKRF.RealWindow
import DifferentialGeometry.Topology.UniformConvergence.LocallyUniformConvergence
import Mathlib.Analysis.Calculus.Deriv.Prod
import DifferentialGeometry.Analysis.Viscosity.Stability
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.HeatTest
import DifferentialGeometry.Geometry.Operator.Laplacian.Coordinates
import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

/-! # Trace inequality for terminal reduced lengths
Adapted from H03-continue KRFShrinker.{Pole,Trace}.
-/

/-! # Removing the regular-pole restriction

The pointwise convergence from H03 is combined with a joint modulus on
the fixed reference scale T. This argument never assumes nonnegative
curvature operator.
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
  {F : AncientFlow I M} {κ b T : ℝ}
  [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]

open Harnack.Height

/-- The pole approaches b from the left, while time and position vary freely. -/
theorem length_joint_left (h : RealControl F) (hi : F.IsTypeI) (p x : M)
    (hb : b ≤ 0) (ht : 0 < T)
    {α : Type*} {l : Filter α} {a r : α → ℝ} {y : α → M}
    (ha : Tendsto a l (𝓝[≤] b)) (hr : Tendsto r l (𝓝 T)) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i => redLength F.S (a i) p (y i) (r i)) l
      (𝓝 (redLength F.S b p x T)) := by
  obtain ⟨K,_,k⟩ := Propagation.cap_of_decay hi
  have hfix : Tendsto (fun i => redLength F.S (a i) p x T) l
      (𝓝 (redLength F.S b p x T)) :=
    ((lcost_pole_continuity h hb ht p x).div_const (2*Real.sqrt T)).tendsto.comp ha
  have hb' : b-T < 0 := sub_neg.mpr (hb.trans_lt ht)
  have htime := (ha.mono_right nhdsWithin_le_nhds).sub_const T
  have hrad (o : M) {z : α → M} (hz : Tendsto z l (𝓝 x)) :
      Tendsto (fun i => (riemannianEDistOf (slice F (a i) ht) o (z i)).toReal) l
        (𝓝 ((riemannianEDistOf (slice F b ht) o x).toReal)) := by
    simp only [slice_radius]
    exact ((Propagation.radius_cont F o x hb').tendsto.comp
      (htime.prodMk_nhds hz)).div_const _
  have hx := hrad x hy
  rw [riemannianEDistOf_self,ENNReal.toReal_zero] at hx
  have hratio : Tendsto (fun i => r i / T) l (𝓝 1) := by
    simpa only [div_self ht.ne'] using hr.div_const T
  let R := (riemannianEDistOf (slice F b ht) p x).toReal + 1
  have hR : (riemannianEDistOf (slice F b ht) p x).toReal < R := lt_add_one _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd,hm⟩ := joint_modulus h k R (half_pos hε)
  filter_upwards [ha.eventually self_mem_nhdsWithin,
    (hrad p hy).eventually (Iio_mem_nhds hR),
    (hrad p (z := fun _ => x) tendsto_const_nhds).eventually (Iio_mem_nhds hR),
    hx.eventually (Iio_mem_nhds hd),
    hratio.eventually (Icc_mem_nhds (by norm_num : (1/2:ℝ) < 1) (by norm_num : (1:ℝ) < 2)),
    Metric.tendsto_nhds.mp hratio d hd,Metric.tendsto_nhds.mp hfix _ (half_pos hε)]
      with i hi hip hiq hix hit hid hie
  rw [Real.dist_eq,abs_sub_comm] at hid
  have hu := hm _ ((show a i ≤ b from hi).trans hb) T ht p x (y i) 1 (by norm_num)
    _ hit (le_of_lt hiq) (le_of_lt hip) hid.le (le_of_lt hix)
  rw [mul_one, mul_div_cancel₀ _ ht.ne',dist_comm] at hu
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hu hie).trans_eq (add_halves ε))

theorem length_continuous (h : RealControl F) (hi : F.IsTypeI) (p : M) (hb : b ≤ 0) :
    ContinuousOn (fun z : ℝ × M => redLength F.S b p z.2 z.1) (Ioi 0 ×ˢ univ) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  exact length_joint_left h hi p z.2 hb hz.1
    (tendsto_const_nhdsWithin (mem_Iic.mpr le_rfl)) continuousAt_fst.tendsto
      continuousAt_snd.tendsto

theorem pole_locally_uniform (h : RealControl F) (hi : F.IsTypeI) (p : M) (hb : b ≤ 0) :
    TendstoLocallyUniformlyOn (fun a (z : ℝ × M) => redLength F.S a p z.2 z.1)
      (fun z => redLength F.S b p z.2 z.1) (𝓝[≤] b) (Ioi 0 ×ˢ univ) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have hv : Tendsto (fun w : ℝ × (ℝ × M) => w.2)
      ((𝓝[≤] b) ×ˢ 𝓝[Ioi 0 ×ˢ univ] z) (𝓝 z) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hu := length_joint_left h hi p z.2 hb hz.1
    (a := fun w : ℝ × (ℝ × M) => w.1) tendsto_fst hv.fst_nhds hv.snd_nhds
  have hw := (length_continuous h hi p hb z hz).tendsto.comp
    (show Tendsto (fun w : ℝ × (ℝ × M) => w.2) ((𝓝[≤] b) ×ˢ 𝓝[Ioi 0 ×ˢ univ] z)
      (𝓝[Ioi 0 ×ˢ univ] z) from tendsto_snd)
  exact (hw.prodMk_nhds hu).mono_right (nhds_le_uniformity _)

end AncientKRF.RealReduced
end

/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/ReducedLengthHeatTest.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for the real case use the closed ancient Ricci flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/

/-! # The trace inequality for lower test functions, including the terminal pole -/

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
theorem trace_lower_test_of_regular_base
    (hF : RealControl F)
    {T tau : ℝ} (hT : T < 0) (htau : 0 < tau)
    (p q : M) (phi : ℝ × M → ℝ) (d : ℝ)
    (hphi : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => phi (tau, y)) q)
    (hdt : HasDerivAt (fun t => phi (t, q)) d tau)
    (hmin : IsLocalMin (fun z : ℝ × M => redLength F.S T p z.2 z.1 - phi z) (tau, q)) :
    d + laplacian (I := I) (leviCivitaConnection (I := I) (F.S.metric (T - tau)))
        (F.S.metric (T - tau)) (fun y => phi (tau, y)) q ≤
      ((Module.finrank ℝ E : ℝ) / 2 - redLength F.S T p q tau) / tau := by
  obtain ⟨K,_,hK⟩ := curvature_sq hF.bounded
  exact redLength_time_deriv_add_laplacian_lower_test F.S F.onPast (K^2) T (tau + 1) tau
    (F.complete T hT.le) htau (lt_add_one _) (fun _ ht => ht.2.trans_lt hT)
    (fun t ht y => hK t (ht.2.trans hT.le) y) p q phi d hphi hdt hmin

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
private theorem redLength_heat_lower_test_in_chart_of_regular_base
    (hF : RealControl F) {T tau : ℝ} (hT : T < 0) (htau : 0 < tau)
    (p a q : M) (hq : q ∈ (chartAt H a).source) (phi : ℝ × E → ℝ)
    (hphi : ContDiffAt ℝ 2 phi (tau, extChartAt I a q))
    (hmin : IsLocalMin (fun z : ℝ × E => redLength F.S T p ((extChartAt I a).symm z.2) z.1 - phi z)
      (tau, extChartAt I a q)) :
    fderiv ℝ phi (tau, extChartAt I a q) (1, 0) +
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (F.S.metric (T - tau)) a i j (extChartAt I a q) *
          (fderiv ℝ (fderiv ℝ phi) (tau, extChartAt I a q) (0, chartModelBasis E i) (0, chartModelBasis E j) -
            ∑ k : Fin (Module.finrank ℝ E),
              ChartBridge.Christoffel.chartChristoffel (I := I) (F.S.metric (T - tau)) a i j k (extChartAt I a q) *
                fderiv ℝ phi (tau, extChartAt I a q) (0, chartModelBasis E k))) ≤
      ((Module.finrank ℝ E : ℝ) / 2 - redLength F.S T p q tau) / tau := by
  have hqs : q ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hq
  have hmap : ContinuousAt (fun z : ℝ × M => (z.1, extChartAt I a z.2)) (tau, q) :=
    continuousAt_fst.prodMk ((mdifferentiableAt_extChartAt (I := I) hq).continuousAt.comp continuousAt_snd)
  have htest : IsLocalMin (fun z : ℝ × M => redLength F.S T p z.2 z.1 - phi (z.1, extChartAt I a z.2))
      (tau, q) := by
    have hsrc : ∀ᶠ z : ℝ × M in 𝓝 (tau, q), z.2 ∈ (extChartAt I a).source :=
      continuous_snd.continuousAt.eventually (by
        change (extChartAt I a).source ∈ 𝓝 q
        simpa only [extChartAt_source] using (chartAt H a).open_source.mem_nhds hq)
    filter_upwards [hmap.tendsto.eventually hmin, hsrc] with z hz hzs
    simpa only [(extChartAt I a).left_inv hzs, (extChartAt I a).left_inv hqs] using hz
  have hs : ContDiffAt ℝ 2 (fun y => phi (tau, y)) (extChartAt I a q) :=
    hphi.comp (extChartAt I a q) (contDiffAt_const.prodMk contDiffAt_id)
  have hsM : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => phi (tau, extChartAt I a y)) q :=
    hs.contMDiffAt.comp q (contMDiffAt_extChartAt' hq)
  have ht := (hphi.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt tau
    ((hasDerivAt_id tau).prodMk (hasDerivAt_const tau (extChartAt I a q)))
  have h := trace_lower_test_of_regular_base F hF hT htau p q
    (fun z => phi (z.1, extChartAt I a z.2)) (fderiv ℝ phi (tau, extChartAt I a q) (1, 0))
    hsM (by simpa only [Function.comp_def, id_eq] using ht) htest
  rwa [laplacian_time_slice_comp_extChartAt (F.S.metric (T - tau)) a hq phi hphi] at h

private def reducedLengthHeatOperatorInChart (a : M) (T : ℝ) (z : ℝ × E) (r : ℝ)
    (P : (ℝ × E) →L[ℝ] ℝ) (A : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ) : ℝ :=
  ((Module.finrank ℝ E : ℝ) / 2 - r) / z.1 - P (1, 0) -
    ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) (F.S.metric (T - z.1)) a i j z.2 *
        (A (0, chartModelBasis E i) (0, chartModelBasis E j) -
          ∑ k : Fin (Module.finrank ℝ E),
            ChartBridge.Christoffel.chartChristoffel (I := I) (F.S.metric (T - z.1)) a i j k z.2 * P (0, chartModelBasis E k))

omit [I.Boundaryless] [BoundarylessManifold I M] [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] in
private theorem ancient_metric_joint_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : ℝ × M => (⟨z.2, (F.S.metric z.1).inner z.2⟩ :
      Bundle.TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (Iio 0 ×ˢ univ) := by
  exact F.smooth.mono (Set.prod_mono Iio_subset_Iic_self (Subset.refl _))

omit [BoundarylessManifold I M] [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] in
private theorem reducedLengthHeatOperatorInChart_continuousOn (a : M) :
    ContinuousOn (fun w : ℝ × ((ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ) ×
        ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ)) =>
      reducedLengthHeatOperatorInChart F a w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2)
      (Iic 0 ×ˢ ((Ioi 0 ×ˢ (extChartAt I a).target) ×ˢ univ)) := by
  let _ : NormedAddCommGroup ((ℝ × E) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ ((ℝ × E) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let Z := (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ) × ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ)
  let V : Set (ℝ × Z) := Iic 0 ×ˢ ((Ioi 0 ×ˢ (extChartAt I a).target) ×ˢ univ)
  have hmap : ContinuousOn (fun w : ℝ × Z => (w.1 - w.2.1.1, w.2.1.2)) V := by dsimp only [Z]; fun_prop
  have hmaps : MapsTo (fun w : ℝ × Z => (w.1 - w.2.1.1, w.2.1.2)) V
      (Iio 0 ×ˢ interior (extChartAt I a).target) := by
    intro w hw
    change w.1 - w.2.1.1 < 0 ∧ w.2.1.2 ∈ interior (extChartAt I a).target
    exact ⟨sub_neg.mpr (show w.1 < w.2.1.1 from hw.1.trans_lt hw.2.1.1),
      by simpa only [(isOpen_extChartAt_target (I := I) a).interior_eq] using hw.2.1.2⟩
  have hA (i j : Fin (Module.finrank ℝ E)) : ContinuousOn
      (fun w : ℝ × Z => chartInvGramOnE (I := I) (F.S.metric (w.1 - w.2.1.1)) a i j w.2.1.2) V := by
    have hh := (DifferentialGeometry.Geometry.Metric.Family.Regularity.chartInvGramOnE_continuousOn_of_contMDiffOn F.S.metric (ancient_metric_joint_smooth F) a i j).comp hmap hmaps
    exact hh
  have hC (i j k : Fin (Module.finrank ℝ E)) : ContinuousOn
      (fun w : ℝ × Z => ChartBridge.Christoffel.chartChristoffel (I := I) (F.S.metric (w.1 - w.2.1.1)) a i j k w.2.1.2) V := by
    have hh := (DifferentialGeometry.Geometry.Metric.Family.Regularity.chartChristoffelOnE_continuousOn_of_contMDiffOn F.S.metric (ancient_metric_joint_smooth F) (uniqueDiffOn_Iio 0) a i j k).comp hmap hmaps
    exact hh
  change ContinuousOn (fun w : ℝ × Z =>
    ((Module.finrank ℝ E : ℝ) / 2 - w.2.2.1) / w.2.1.1 - w.2.2.2.1 (1, 0) -
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (F.S.metric (w.1 - w.2.1.1)) a i j w.2.1.2 *
          (w.2.2.2.2 (0, chartModelBasis E i) (0, chartModelBasis E j) -
            ∑ k : Fin (Module.finrank ℝ E),
              ChartBridge.Christoffel.chartChristoffel (I := I) (F.S.metric (w.1 - w.2.1.1)) a i j k w.2.1.2 *
                w.2.2.2.1 (0, chartModelBasis E k))) V
  have hp (v : ℝ × E) : ContinuousOn (fun w : ℝ × Z => w.2.2.2.1 v) V := by
    exact (continuous_snd.snd.snd.fst.clm_apply continuous_const).continuousOn
  have hp' (v u : ℝ × E) : ContinuousOn (fun w : ℝ × Z => w.2.2.2.2 v u) V := by
    exact ((continuous_snd.snd.snd.snd.clm_apply continuous_const).clm_apply
      continuous_const).continuousOn
  have hfirst : ContinuousOn (fun w : ℝ × Z =>
      ((Module.finrank ℝ E : ℝ) / 2 - w.2.2.1) / w.2.1.1) V :=
    (continuousOn_const.sub continuousOn_snd.snd.fst).div
      continuousOn_snd.fst.fst (fun w hw => hw.2.1.1.ne')
  exact (hfirst.sub (hp _)).sub (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => (hA i j).mul
      ((hp' _ _).sub (continuousOn_finsetSum _ fun k _ => (hC i j k).mul (hp _))))


theorem trace_lower_test_in_chart
    (hF : RealControl F) (hi : F.IsTypeI) {tau : ℝ} (htau : 0 < tau)
    (p a q : M) (hq : q ∈ (chartAt H a).source) (phi : ℝ × E → ℝ)
    (hphi : ContDiffAt ℝ 2 phi (tau, extChartAt I a q))
    (hmin : IsLocalMin (fun z : ℝ × E => redLength F.S 0 p ((extChartAt I a).symm z.2) z.1 - phi z)
      (tau, extChartAt I a q)) :
    fderiv ℝ phi (tau, extChartAt I a q) (1, 0) +
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (F.S.metric (-tau)) a i j (extChartAt I a q) *
          (fderiv ℝ (fderiv ℝ phi) (tau, extChartAt I a q) (0, chartModelBasis E i) (0, chartModelBasis E j) -
            ∑ k : Fin (Module.finrank ℝ E),
              ChartBridge.Christoffel.chartChristoffel (I := I) (F.S.metric (-tau)) a i j k (extChartAt I a q) *
                fderiv ℝ phi (tau, extChartAt I a q) (0, chartModelBasis E k))) ≤
      ((Module.finrank ℝ E : ℝ) / 2 - redLength F.S 0 p q tau) / tau := by
  let U : Set (ℝ × E) := Ioi 0 ×ˢ (extChartAt I a).target
  let f : ℝ → (ℝ × E) → ℝ := fun T z => redLength F.S T p ((extChartAt I a).symm z.2) z.1
  have hU : IsOpen U := isOpen_Ioi.prod (isOpen_extChartAt_target (I := I) a)
  have hle : (𝓝[<] (0 : ℝ)) ≤ 𝓝[≤] (0 : ℝ) := nhdsWithin_mono _ Iio_subset_Iic_self
  have hmap : ContinuousOn (fun z : ℝ × E => (z.1, (extChartAt I a).symm z.2)) U :=
    continuousOn_fst.prodMk ((continuousOn_extChartAt_symm a).comp continuousOn_snd (fun _ hz => hz.2))
  have hmaps : MapsTo (fun z : ℝ × E => (z.1, (extChartAt I a).symm z.2)) U (Ioi 0 ×ˢ univ) :=
    fun _ hz => ⟨hz.1, mem_univ _⟩
  have hf : ∀ᶠ T in 𝓝[<] (0 : ℝ), ContinuousOn (f T) U := by
    filter_upwards [self_mem_nhdsWithin] with T hT
    have hc := length_continuous hF hi p (b := T) (show T < 0 from hT).le
    have hh := hc.comp hmap hmaps
    exact hh
  have hconv : TendstoLocallyUniformlyOn f (f 0) (𝓝[<] (0 : ℝ)) U := by
    have hbase := pole_locally_uniform hF hi p (b := 0) le_rfl
    have hlocal := hbase.comp (fun z : ℝ × E => (z.1, (extChartAt I a).symm z.2)) hmaps hmap
    exact hlocal.mono_left hle
  let Z := (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ) × ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ)
  have hH : ContinuousOn (fun z : Z => reducedLengthHeatOperatorInChart F a 0 z.1 z.2.1 z.2.2.1 z.2.2.2)
      (U ×ˢ univ) := by
    have hM : ContinuousOn (fun z : Z => ((0 : ℝ), z)) (U ×ˢ univ) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hmapsH : MapsTo (fun z : Z => ((0 : ℝ), z)) (U ×ˢ univ) (Iic 0 ×ˢ (U ×ˢ univ)) :=
      fun _ hz => ⟨mem_Iic.mpr le_rfl, hz⟩
    have hh := (reducedLengthHeatOperatorInChart_continuousOn F a).comp hM hmapsH
    exact hh
  have hHconv : TendstoLocallyUniformlyOn
      (fun T (z : Z) => reducedLengthHeatOperatorInChart F a T z.1 z.2.1 z.2.2.1 z.2.2.2)
      (fun z => reducedLengthHeatOperatorInChart F a 0 z.1 z.2.1 z.2.2.1 z.2.2.2)
      (𝓝[<] (0 : ℝ)) (U ×ˢ univ) := by
    have hh := ContinuousOn.tendstoLocallyUniformlyOn
      (F := fun T (z : Z) => reducedLengthHeatOperatorInChart F a T z.1 z.2.1 z.2.2.1 z.2.2.2)
      (s := Iic 0) (u := U ×ˢ univ) (a := (0 : ℝ))
      (reducedLengthHeatOperatorInChart_continuousOn F a) (mem_Iic.mpr le_rfl)
    exact hh.mono_left hle
  have htests : ∀ᶠ T in 𝓝[<] (0 : ℝ), ∀ z ∈ U, ∀ psi : ℝ × E → ℝ, ContDiffAt ℝ 2 psi z →
      IsLocalMin (fun y => f T y - psi y) z →
        0 ≤ reducedLengthHeatOperatorInChart F a T z (f T z) (fderiv ℝ psi z) (fderiv ℝ (fderiv ℝ psi) z) := by
    have htime : ∀ᶠ T in 𝓝[<] (0 : ℝ), T < 0 := self_mem_nhdsWithin
    filter_upwards [htime] with T hT
    intro z hz psi hpsi htest
    have hzs : (extChartAt I a).symm z.2 ∈ (chartAt H a).source := by
      simpa only [extChartAt_source] using (extChartAt I a).map_target hz.2
    have hright := (extChartAt I a).right_inv hz.2
    have hh := redLength_heat_lower_test_in_chart_of_regular_base F hF hT hz.1 p a
      ((extChartAt I a).symm z.2) hzs psi
      (by simpa only [hright, Prod.mk.eta] using hpsi)
      (by simpa only [hright, Prod.mk.eta, f] using htest)
    simp only [hright, Prod.mk.eta] at hh
    dsimp only [reducedLengthHeatOperatorInChart, f]
    linarith only [hh]
  have hqs : q ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hq
  have hx : (tau, extChartAt I a q) ∈ U := ⟨htau, (extChartAt I a).map_source hqs⟩
  have hh := DifferentialGeometry.Analysis.Viscosity.lower_test_ge_of_tendstoLocallyUniformlyOn
    hU hf hconv hH hHconv htests hx phi hphi hmin
  simp only [reducedLengthHeatOperatorInChart, f, (extChartAt I a).left_inv hqs, zero_sub] at hh
  linarith only [hh]

theorem trace_lower_test
    (hF : RealControl F) (hi : F.IsTypeI) {tau : ℝ} (htau : 0 < tau)
    (p q : M) (phi : ℝ × M → ℝ)
    (hphi : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 phi (tau, q))
    (hmin : IsLocalMin (fun z : ℝ × M => redLength F.S 0 p z.2 z.1 - phi z) (tau, q)) :
    deriv (fun t => phi (t, q)) tau +
      laplacian (I := I) (leviCivitaConnection (I := I) (F.S.metric (-tau))) (F.S.metric (-tau))
        (fun y => phi (tau, y)) q ≤
      ((Module.finrank ℝ E : ℝ) / 2 - redLength F.S 0 p q tau) / tau := by
  let psi : ℝ × E → ℝ := fun z => phi (z.1, (extChartAt I q).symm z.2)
  have hq : q ∈ (chartAt H q).source := mem_chart_source H q
  have hqs : q ∈ (extChartAt I q).source := by simpa only [extChartAt_source] using hq
  have hqt : extChartAt I q q ∈ (extChartAt I q).target := (extChartAt I q).map_source hqs
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I 2 (extChartAt I q).symm (extChartAt I q q) :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt ((isOpen_extChartAt_target (I := I) q).mem_nhds hqt)
  have hmap : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) 2
      (fun z : ℝ × E => (z.1, (extChartAt I q).symm z.2)) (tau, extChartAt I q q) :=
    contDiffAt_fst.contMDiffAt.prodMk (hsymm.comp (tau, extChartAt I q q) contDiffAt_snd.contMDiffAt)
  have hpsi : ContDiffAt ℝ 2 psi (tau, extChartAt I q q) := by
    have hphi' : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 phi
        (tau, (extChartAt I q).symm (extChartAt I q q)) := by
      simpa only [(extChartAt I q).left_inv hqs] using hphi
    exact (hphi'.comp (tau, extChartAt I q q) hmap).contDiffAt
  have hcontact : IsLocalMin (fun z : ℝ × E =>
      redLength F.S 0 p ((extChartAt I q).symm z.2) z.1 - psi z) (tau, extChartAt I q q) := by
    have ht : Tendsto (fun z : ℝ × E => (z.1, (extChartAt I q).symm z.2))
        (𝓝 (tau, extChartAt I q q)) (𝓝 (tau, q)) := by
      simpa only [(extChartAt I q).left_inv hqs] using hmap.continuousAt.tendsto
    change ∀ᶠ z : ℝ × E in 𝓝 (tau, extChartAt I q q),
      redLength F.S 0 p ((extChartAt I q).symm (extChartAt I q q)) tau - psi (tau, extChartAt I q q) ≤
        redLength F.S 0 p ((extChartAt I q).symm z.2) z.1 - psi z
    simpa only [psi, (extChartAt I q).left_inv hqs] using ht.eventually hmin
  have htest := trace_lower_test_in_chart F hF hi htau p q q hq psi hpsi hcontact
  have hdt : deriv (fun t => phi (t, q)) tau = fderiv ℝ psi (tau, extChartAt I q q) (1, 0) := by
    have ht := (hpsi.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt tau
      ((hasDerivAt_id tau).prodMk (hasDerivAt_const tau (extChartAt I q q)))
    simpa only [Function.comp_def, id_eq, psi, (extChartAt I q).left_inv hqs] using ht.deriv
  have hspace : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => phi (tau, y)) q :=
    hphi.comp q (contMDiffAt_const.prodMk contMDiffAt_id)
  have hspacepsi : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => psi (tau, extChartAt I q y)) q :=
    ((hpsi.comp (extChartAt I q q) (contDiffAt_const.prodMk contDiffAt_id)).contMDiffAt).comp q
      (contMDiffAt_extChartAt' hq)
  have heq : (fun y => phi (tau, y)) =ᶠ[𝓝 q] (fun y => psi (tau, extChartAt I q y)) := by
    have hsrc : (extChartAt I q).source ∈ 𝓝 q := by
      simpa only [extChartAt_source] using (chartAt H q).open_source.mem_nhds hq
    filter_upwards [hsrc] with y hy
    exact (congrArg (fun z => phi (tau, z)) ((extChartAt I q).left_inv hy)).symm
  have heq0 : phi (tau, q) = psi (tau, extChartAt I q q) := heq.self_of_nhds
  have hcov : IsMetricCompatible (I := I) (leviCivitaConnection (I := I) (F.S.metric (-tau)))
      (F.S.metric (-tau)) := by
    simpa only [leviCivitaConnection] using
      leviCivitaConnection_isMetricCompatible (I := I) (F.S.metric (-tau))
  have hminEq' : IsLocalMin (fun y => psi (tau, extChartAt I q y) - phi (tau, y)) q := by
    filter_upwards [heq] with y hy
    change psi (tau, extChartAt I q q) - phi (tau, q) ≤ psi (tau, extChartAt I q y) - phi (tau, y)
    rw [heq0, hy, sub_self, sub_self]
  have hlap := laplacian_le_of_isLocalMin_sub (leviCivitaConnection (I := I) (F.S.metric (-tau)))
    (F.S.metric (-tau)) hcov BoundarylessManifold.isInteriorPoint hspacepsi hspace hminEq'
  apply (add_le_add le_rfl hlap).trans
  rw [hdt,
    laplacian_time_slice_comp_extChartAt (F.S.metric (-tau)) q hq psi hpsi]
  exact htest


end AncientKRF.RealReduced
end
