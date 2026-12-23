import KRFPropagation.Fixed
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarZeroPropagation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.FlowOfMetric

/-! # Positivity at the mark

Use only a closed slab strictly inside the limiting time interval.
In particular no regularity of the limit at time zero is needed.
-/

noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 1450000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F J κ} (c : Seed B)


open DifferentialGeometry.RicciFlow

/-- One positive value of a backward limit forces positivity on its slice. -/
theorem positive_slice {s : ℝ} (hs : s < 0)
    {y : (space c).M} (hy : 0 < (limit c).scalar s y) (z : (space c).M) :
    0 < (limit c).scalar s z := by
  let D := RealTimeInterval.infiniteOpen 0 (-1) (by norm_num)
  let X := flowOfMetric D (space c) (limit c).metric (full c).solution
  have nn (r : ℝ) (hr : r < 0) (x : (space c).M) : 0 ≤ (limit c).scalar r x :=
    (pointwise_pinching ((full c).kahler r hr) x ((full c).bk r hr x)).1
  have hsub : Set.Icc (s-1) (s/2) ⊆ D.regular := by
    intro r hr
    show r < 0
    linarith only [hr.2, hs]
  by_contra! h
  have hz : (limit c).scalar s z = 0 := h.antisymm (nn s hs z)
  have vanish := scalar_slice_zero_of_nonnegative_slab X (full c).connected
    (show s-1 < s by linarith) (show s < s/2 by linarith only [hs]) hsub
    (fun r hr x => nn r (hsub hr) x) z hz
  exact hy.ne' (vanish y)

/-- A point with uniformly positive rescaled scalar remaining in a bounded
rescaled ball suffices. There is no assertion about the limit of its coordinates. -/
theorem positive_everywhere {δ : ℝ} (ha : 0 < A) (hd : 0 < δ) (h : Visible B A δ) :
    ∀ z : (space c).M, 0 < (limit c).scalar (-1) z := by
  obtain ⟨y,_,hy⟩ := positive_in_limit c ha hd h
  have hp : 0 < (limit c).scalar (-1) y := lt_of_lt_of_le (half_pos hd) hy
  exact positive_slice c (by norm_num : (-1:ℝ) < 0) hp

theorem positive_mark {δ : ℝ} (ha : 0 < A) (hd : 0 < δ) (h : Visible B A δ) :
    0 < (limit c).scalar (-1) (space c).basepoint :=
  positive_everywhere c ha hd h _

/-- Uniformly visible curvature precludes decay to zero of the marked scalars
along the entire sequence. The comparison maps and time extraction are those
of the supplied canonical seed. -/
theorem cannot_decay (d : Seed B) {δ : ℝ} (ha : 0 < A) (hd : 0 < δ) (h : Visible B A δ)
    (hu : Tendsto (fun i => B.T i * F.S.scalar (-B.T i) (B.p i)) atTop (𝓝 0)) :
    False := by
  have hz : (limit d).scalar (-1) (space d).basepoint = 0 :=
    tendsto_nhds_unique (full d).scalar (hu.comp (full d).mono.tendsto_atTop)
  exact (positive_mark d ha hd h).ne' hz

end Backward
end AncientKRF
