import FullKRF.WindowSequence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.ClosedWindow

/-! # Complete Kähler flows on the closed interval of Theorem 3.15 -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Metric.Family
variable {S : SolutionFamily (I := 𝓡 n) (M := M)} {i m : ℕ} {Q C ε : ℝ}
/-- All hypotheses on the flow, with noncompactness kept separate. -/
structure FiniteKahler (S : SolutionFamily (I := 𝓡 n) (M := M))
    (J : TangentJ (𝓡 n) M) (κ : ℝ) : Prop where
  solves : IsSolutionOn S (RealTimeInterval.closed 0 2 (by norm_num))
  complete : ∀ t ∈ Icc (0:ℝ) 2, RiemannianMetricComplete (S.metric t)
  kahler : ∀ t ∈ Icc (0:ℝ) 2, IsKahler (S.metric t) J
  bk : ∀ t ∈ Icc (0:ℝ) 2, ∀ x, BKAt (S.metric t) J x
  nc : ∀ t ∈ Icc (0:ℝ) 2, SliceNoncollapsed (S.metric t) κ

namespace FiniteKahler

theorem positive (h : FiniteKahler S J κ) : 0 < κ :=
  (h.nc 0 (by simp)).1

theorem zoom_solves (h : FiniteKahler S J κ) (hq : 0 < Q)
    (ht : t ≤ 2) (hl : 0 ≤ t + (-((i:ℝ)+2))/Q)
    (a : ℝ) (ha : -((i:ℝ)+2) ≤ a) (ha' : a < 0) :
    IsSolutionOn (parabolicSolution S t Q hq) (RealTimeInterval.closed a 0 ha'.le) := by
  have he : 0 ≤ t - (-a)/Q := by
    rw [neg_div]
    linarith [div_le_div_of_nonneg_right ha hq.le]
  have hsol := isSolutionOn_parabolicClosedWindow S h.solves (T := t) hq
    (neg_nonneg.mpr ha'.le) (fun _ hr => ⟨he.trans hr.1,hr.2.trans ht⟩)
    (fun _ hr => ⟨he.trans_lt hr.1,hr.2.trans_le ht⟩)
  simpa only [neg_neg] using hsol

variable [ConnectedSpace M]

theorem terminal_distance (h : FiniteKahler S J κ) (ht : t ∈ Icc (0:ℝ) 2) (hq : 0 < Q)
    (x y : M) (hl : 0 ≤ b)
    (hy : y ∈ riemannianClosedBallOf ((parabolicSolution S t Q hq).metric 0) x b) :
    Real.sqrt Q * (riemannianEDistOf (S.metric 2) x y).toReal ≤ b := by
  have hm := riemannianEDistOf_antitone_of_ricci_nonnegative S h.solves
    (a := t) (b := 2) (fun _ u => ⟨ht.1.trans u.1,u.2⟩)
    (fun _ u => ⟨ht.1.trans_lt u.1,u.2⟩)
    (by
      intro r hr z v
      rw [← metricRicciAt_apply_eq_ricciTensor]
      have hr' : r ∈ Icc (0:ℝ) 2 := ⟨ht.1.trans hr.1.le,hr.2.le⟩
      exact ricci_nonneg (h.kahler r hr') z (h.bk r hr' z) v) x y
  have hd := ENNReal.toReal_mono (riemannianEDistOf_ne_top _ _ _)
    (hm ⟨le_rfl,ht.2⟩ ⟨ht.2,le_rfl⟩ ht.2)
  apply (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg Q)).trans
  rw [parabolicSolution_metric_apply_zero] at hy
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
  rwa [ENNReal.toReal_ofReal hl,riemannianEDistOf_toReal_scaleMetric] at he

end FiniteKahler

end Paper
end AncientKRF
end
