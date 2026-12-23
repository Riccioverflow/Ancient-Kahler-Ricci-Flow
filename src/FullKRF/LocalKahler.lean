import FullKRF.FiniteKahler
import FullKRF.RelativeVolume
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.LocalVolumeOrder
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.LocalDistanceContinuity

/-! # Local data for Lemma 3.14 and monotonicity on a closed time interval -/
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

variable {D : ℝ} {p x : M}

/-- The interval and curvature sign only. No completeness, boundedness
or noncollapse is part of this predicate. -/
structure LocalKahler (S : SolutionFamily (I := 𝓡 n) (M := M))
    (J : TangentJ (𝓡 n) M) (D : ℝ) : Prop where
  pos : 0 < D
  solves : IsSolutionOn S (RealTimeInterval.closed (-D) 0 (neg_nonpos.mpr pos.le))
  kahler : ∀ t ∈ Icc (-D) 0, IsKahler (S.metric t) J
  bk : ∀ t ∈ Icc (-D) 0, ∀ x, BKAt (S.metric t) J x

namespace LocalKahler

variable (h : LocalKahler S J D)
include h

omit [SigmaCompactSpace M] in
theorem zero : (0:ℝ) ∈ Icc (-D) 0 := ⟨neg_nonpos.mpr h.pos.le,le_rfl⟩

omit [SigmaCompactSpace M] in
theorem ricci (ht : t ∈ Icc (-D) 0) (y : M) (v : TangentSpace (𝓡 n) y) :
    0 ≤ ricciTensor (S.metric t) y v v := by
  rw [← metricRicciAt_apply_eq_ricciTensor]
  exact ricci_nonneg (h.kahler t ht) y (h.bk t ht y) v

omit [SigmaCompactSpace M] in
theorem antitone (x y : M) :
    AntitoneOn (fun t => riemannianEDistOf (S.metric t) x y) (Icc (-D) 0) :=
  riemannianEDistOf_antitone_of_ricci_nonnegative S h.solves
    (fun _ hr => hr) (fun _ hr => hr) (fun _ hr => h.ricci (Ioo_subset_Icc_self hr)) x y

omit [SigmaCompactSpace M] in
theorem inner (ht : t ∈ Icc (-D) 0) (x : M) (v : TangentSpace (𝓡 n) x) :
    (S.metric 0).inner x v v ≤ (S.metric t).inner x v v := by
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  have hm := Estimates.metric_inner_antitoneOn_of_ricci_nonnegative_interior S h.solves
    (a := -D) (b := 0) (fun _ hr => hr) (fun _ hr => hr)
    (fun _ hr y w => ricci_nonneg (h.kahler _ (Ioo_subset_Icc_self hr)) y
      (h.bk _ (Ioo_subset_Icc_self hr) y) w) x v
  exact hm ht h.zero ht.2

theorem vol (ht : t ∈ Icc (-D) 0) {U : Set M} (hU : IsOpen U) :
    riemannianVolumeMeasure (𝓡 n) M (S.metric 0) U ≤
      riemannianVolumeMeasure (𝓡 n) M (S.metric t) U := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  simpa only [one_pow, Real.sqrt_one, ENNReal.ofReal_one, one_mul] using
    riemannianVolumeMeasure_le_on (S.metric t) (S.metric 0) hU.measurableSet
      zero_lt_one (fun x _ v => by rw [one_mul]; exact h.inner ht x v)

omit [SigmaCompactSpace M] in
theorem compact (hc : IsCompact (riemannianClosedBallOf (S.metric 0) p 1))
    (ht : t ∈ Icc (-D) 0) :
    IsCompact (riemannianClosedBallOf (S.metric t) p 1) :=
  hc.of_isClosed_subset (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
    (fun y hy => ((h.antitone p y) ht h.zero ht.2).trans hy)

end LocalKahler

/-- Truncation avoids any continuity condition on distant pairs. -/
def capDist (S : SolutionFamily (I := 𝓡 n) (M := M)) (p : M) (t : ℝ) (x : M) :=
  (min (riemannianEDistOf (S.metric t) p x) (ENNReal.ofReal (1/2))).toReal

omit [SigmaCompactSpace M] in
theorem LocalKahler.continuous (h : LocalKahler S J D)
    (hc : IsCompact (riemannianClosedBallOf (S.metric 0) p 1)) :
    ContinuousOn (fun q : ℝ × M => capDist S p q.1 q.2)
      (Icc (-D) 0 ×ˢ (univ : Set M)) := by
  let V : TopologicalSpace.Opens M :=
    ⟨riemannianBallOf (S.metric 0) p 1,
      isOpen_lt (Comparison.Distance.continuous_riemannianEDist _ _) continuous_const⟩
  have hp : p ∈ V := by
    change riemannianEDistOf (S.metric 0) p p < ENNReal.ofReal 1
    rw [riemannianEDistOf_self,ENNReal.ofReal_one]
    exact zero_lt_one
  apply continuousOn_min_edist_toReal_of_compact_protected_domain S h.solves
    (fun _ hr => hr) (fun _ hr => hr) V _ hc
    (riemannianBallOf_subset_riemannianClosedBallOf_of_le _ _ le_rfl) ⟨p,hp⟩
  intro s hs y hy
  exact lt_of_le_of_lt (h.antitone p y hs h.zero hs.2)
    (riemannianBallOf_mono (S.metric s) p (by norm_num : (1:ℝ)/2 ≤ 1) hy)

end Paper
end AncientKRF
end
