import KRFPropagation.DiniTime
import DifferentialGeometry.Geometry.Comparison.DistanceFamily
import DifferentialGeometry.Geometry.Metric.Family.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.TerminalRicci

/-! # An additive distance estimate uniform in the pole time -/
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


open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Metric
open Harnack.Height

variable [ConnectedSpace M]

omit [BoundarylessManifold I M] in
/-- Completeness suffices to obtain time continuity up to either
closed endpoint. We only differentiate at interior times. -/
theorem radius_continuous (F : AncientFlow I M) (p y : M) (hb : b ≤ 0) (a : ℝ) :
    ContinuousOn (fun t => radius F.S p t y) (Icc a b) := by
  have hm := Family.metricTensor_cont_restrict_of_metricFamilySmoothOn
    F.S.metric F.onPast.smoothMetric (show Icc a b ⊆ Iic 0 from fun _ ht => ht.2.trans hb)
  have he := DifferentialGeometry.Geometry.Comparison.continuousOn_riemannianEDistOf
    F.S.metric (J := Icc a b) ordConnected_Icc hm
    (fun t ht => F.complete t (ht.2.trans hb)) p
  have he' : ContinuousOn (fun t => riemannianEDistOf (F.S.metric t) p y) (Icc a b) := by
    simpa only [Function.comp_def, id_eq] using he.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht, mem_univ y⟩)
  exact ENNReal.continuousOn_toReal.comp he'
    (fun _ _ => riemannianEDistOf_ne_top _ _ _)

/-- The origin 1 in the reflected time is fixed by the decay cap.
At an interior time s the denominator of the cap is exactly s. -/
theorem radius_dini (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hk : 0 < K) (hdim : 2 ≤ Module.finrank ℝ E)
    (p y : M) {s : ℝ} (hs : 1 < s) :
    UpperRightDiniLE (fun t => radius F.S p (1-t) y) s
      (2*((Module.finrank ℝ E : ℝ)+1)*K/Real.sqrt s) := by
  have hs' := zero_lt_one.trans hs
  have ht : 1-s < 0 := sub_neg.mpr hs
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hd := upperRightDiniLE_moving_distance_of_endpoint_ricci_bounds_of_two_le_finrank
    F.S F.onPast hdim (T := 1) hs' hk ht (F.complete _ ht.le)
    (fun _ : ℝ => p) (fun _ : ℝ => y) contMDiffAt_const contMDiffAt_const
    (vx := 0) (vy := 0) (by simp [mfderiv_const]) (by simp [mfderiv_const]) (by
      intro z w _
      have hr := Radial.ricci_diag (h.kahler _ ht.le) z (h.bk _ ht.le z) w
      have hw : ricciTensor (F.S.metric (1-s)) z w w ≤
          F.S.scalar (1-s) z * (F.S.metric (1-s)).inner z w w := by
        exact hr
      have hc := k _ ht.le z
      rw [Propagation.clock_sq ht.le,show 1-(1-s) = s by ring] at hc
      have hk' : K^2/s ≤ 3*K^2/s := by
        exact div_le_div_of_nonneg_right (by linarith [sq_nonneg K]) hs'.le
      exact hw.trans (mul_le_mul_of_nonneg_right (hc.trans hk') (metric_inner_self_nonneg _ _ _)))
  rw [add_zero,add_zero] at hd
  exact hd

def distortion (n : ℕ) (K : ℝ) := 2 * (2*((n:ℝ)+1)*K)

theorem distortion_pos (n : ℕ) (hk : 0 < K) : 0 < distortion n K := by
  unfold distortion
  positivity

theorem radius_growth (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hk : 0 < K) (hdim : 2 ≤ Module.finrank ℝ E) (hb : b ≤ 0) (ht : 0 < T)
    (p y : M) :
    radius F.S p (b-T) y ≤ radius F.S p b y +
      distortion (Module.finrank ℝ E) K*(Real.sqrt (1-b+T) - Real.sqrt (1-b)) := by
  have hu : 0 < 1-b := by linarith
  have hv : 1-b < 1-b+T := lt_add_of_pos_right _ ht
  let g := fun s : ℝ => radius F.S p (1-s) y
  have hc : ContinuousOn g (Icc (1-b) (1-b+T)) := by
    refine (radius_continuous F p y hb (b-T)).comp
      (f := fun s : ℝ => 1-s) (continuous_const.sub continuous_id).continuousOn ?_
    intro s hs
    exact ⟨by linarith only [hs.2],by linarith only [hs.1]⟩
  have hi := integrate_inverse_root hu hv hc
    (c := 2*((Module.finrank ℝ E : ℝ)+1)*K)
    (fun s hs => radius_dini h k hk hdim p y (by linarith only [hs.1,hb] : 1 < s))
  simp only [g,show 1-(1-b+T) = b-T by ring,show 1-(1-b) = b by ring] at hi
  exact hi

theorem additive_growth (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hk : 0 < K) (hdim : 2 ≤ Module.finrank ℝ E) (hb : b ≤ 0) (ht : 0 < T)
    (p y : M) :
    radius F.S p (b-T) y ≤ radius F.S p b y +
      distortion (Module.finrank ℝ E) K*Real.sqrt T := by
  have hu : 0 ≤ 1-b := by linarith
  have hv : Real.sqrt (1-b+T) ≤ Real.sqrt (1-b) + Real.sqrt T := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [add_sq,Real.sq_sqrt hu,Real.sq_sqrt ht.le]
    linarith only [show 0 ≤ 2*Real.sqrt (1-b)*Real.sqrt T by positivity]
  exact (radius_growth h k hk hdim hb ht p y).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [hv])
      (distortion_pos _ hk).le))

end AncientKRF.Reduced
