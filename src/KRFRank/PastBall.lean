import KRFRank.PastTrace
import KRFFactor.Volume
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.Monotonicity
import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.LocalVolumeOrder

/-! # Comparing the volume of a low-scalar ball across one parabolic time -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Factor
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
local notation "N" => Module.finrank ℝ E
local notation "Idx" => Fin (Module.finrank ℝ E)
variable [SigmaCompactSpace M]


open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [ConnectedSpace M] [T2Space (TangentBundle I M)] [NeZero (Module.finrank ℝ E)]
  {F : AncientFlow I M} {t r : ℝ}

theorem past_metric_comparison (hk : F.Kahler J) (hn : F.HasBK J)
    (hc : F.UniformCurvature) (ht : t ≤ 0) (hr : 0 < r) (x : M)
    (hx : F.S.scalar t x ≤ 1/r^2) (v : TangentSpace I x) :
    (F.S.metric (t-r^2)).inner x v v ≤
      Real.exp (4*(N:ℝ)^4) * (F.S.metric t).inner x v v := by
  let L := 2*(N:ℝ)^2 * (1/r^2)
  have hL : 0 ≤ L := by unfold L; positivity
  have ha : t-r^2 ≤ t := sub_le_self _ (sq_nonneg _)
  have hRm (u : ℝ) (hu : u ∈ Icc (t-r^2) t) :
      normSq0S (F.S.metric u) x 4 (F.S.rm04 u x) ≤ L^2 := by
    have hs := (AncientFlow.scalar_monotone_of_bounded hk hn hc x
      (hu.2.trans ht) ht hu.2).trans hx
    have hh := (pointwise_pinching (hk u (hu.2.trans ht)) x (hn u (hu.2.trans ht) x)).2
    have hb : rmNorm (F.S.metric u) x ≤ L :=
      hh.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    have hq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
    rwa [Real.sq_sqrt (normSq0S_nonneg _ _ _ _)] at hq
  have hm := (metric_inner_exp_bounds_of_curvature_bound F.S F.onPast
    (fun _ h => h.2.trans ht) (fun _ h => h.2.trans_le ht) x hRm
    ⟨le_rfl,ha⟩ ⟨ha,le_rfl⟩ v).2
  rw [Real.sqrt_sq hL,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ha),
    sub_sub_cancel,show 2*(N:ℝ)^2*L*r^2 = 4*(N:ℝ)^4 by unfold L; field_simp; ring] at hm
  exact hm

def volumeLoss (n : ℕ) : ℝ := Real.sqrt (Real.exp (4*(n:ℝ)^4)^n)

theorem volumeLoss_pos (n : ℕ) : 0 < volumeLoss n := by unfold volumeLoss; positivity

theorem past_ball_comparison (hk : F.Kahler J) (hn : F.HasBK J)
    (hc : F.UniformCurvature) (ht : t ≤ 0) (hr : 0 < r) (p : M)
    (hs : ∀ x ∈ riemannianBallOf (F.S.metric t) p r, F.S.scalar t x ≤ 1/r^2) :
    vol (F.S.metric (t-r^2)) p r ≤ ENNReal.ofReal (volumeLoss N) * vol (F.S.metric t) p r := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  have ha : t-r^2 ≤ t := sub_le_self _ (sq_nonneg _)
  have sub : riemannianBallOf (F.S.metric (t-r^2)) p r ⊆ riemannianBallOf (F.S.metric t) p r := by
    intro y hy
    have hm := riemannianEDistOf_antitone_of_ricci_nonnegative F.S F.onPast
      (a := t-r^2) (b := t) (fun _ h => h.2.trans ht) (fun _ h => h.2.trans_le ht)
      (by
        intro u hu z v
        rw [← metricRicciAt_apply_eq_ricciTensor]
        exact ricci_nonneg (hk u (hu.2.le.trans ht)) z (hn u (hu.2.le.trans ht) z) v) p y
    exact lt_of_le_of_lt (hm ⟨le_rfl,ha⟩ ⟨ha,le_rfl⟩ ha) hy
  refine (MeasureTheory.measure_mono (μ := riemannianVolumeMeasure I M
    (F.S.metric (t-r^2))) sub).trans ?_
  exact riemannianVolumeMeasure_le_on _ _ (Metric.isOpen_riemannianBallOf _ _ _).measurableSet
    (Real.exp_pos _) (fun x hx => past_metric_comparison hk hn hc ht hr x (hs x hx))

end Factor
end AncientKRF
end
