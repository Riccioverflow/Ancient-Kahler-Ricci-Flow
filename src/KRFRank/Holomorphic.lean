import KRFRank.Spatial
import KRFCover.Synge
import KRFPast.Inclusive
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Tensor

/-! # Positive Ricci directions have strictly positive holomorphic sectional curvature
The spatial tensor test and the evolution of the Riemann tensor are used at
an interior time. The complex structure and the tangent vector stay fixed.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1800000


open Set Filter DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open scoped Topology
variable [SigmaCompactSpace M] {F : AncientFlow I M}

theorem AncientFlow.positive_bisec_self (hk : F.Kahler J) (hb : F.HasBK J)
    {t : ℝ} (ht : t < 0) {p : M} {x : TangentSpace I p}
    (hr : 0 < ricciTensor (F.S.metric t) p x x) :
    0 < bisec (paperRm (F.S.metric t) p) (J p) x x := by
  have ha := hk t ht.le
  have hc := hb t ht.le
  refine lt_of_le_of_ne ((complexBK_iff (ha.identities p)).mp (hc p) x x) ?_
  intro hz
  have hn := hz.symm
  let v := vec4 (I := I) x (J p x) x (J p x)
  have he : metricRm04 (F.S.metric t) p v = 0 := by
    simpa only [v, bisec, paperRm, metricRm04StandardAt_apply, neg_eq_zero,
      metricRm04_apply] using hn
  have hm : IsLocalMax (fun s => metricRm04 (F.S.metric s) p v) t := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (Sectional.nonpos (hk s (le_of_lt hs)) p (hb s (le_of_lt hs) p) x).trans_eq he.symm
  have hd := riemann_hasDerivAt_of_solution F.S F.onPast ⟨t,ht⟩ p v
  have h := hm.hasDerivAt_eq_zero hd
  change roughLap0SField (F.S.metric t) (metricRm04 (F.S.metric t)) p v -
    2 * curvatureQuadraticCombination (F.S.metric t) (metricRm04 (F.S.metric t)) p v -
    ricciDrift (F.S.metric t) p v = 0 at h
  dsimp only [v] at h
  rw [Sectional.drift ha (hc p) hn] at h
  linarith only [h, Sectional.spatial ha hc hn, Sectional.reaction ha (hc p) hn hr]

theorem AncientFlow.positive_holomorphic (hk : F.Kahler J) (hb : F.HasBK J)
    {t : ℝ} (ht : t < 0)
    (hr : ∀ p (x : TangentSpace I p), x ≠ 0 → 0 < ricciTensor (F.S.metric t) p x x) :
    Cover.PositiveHolomorphic (F.S.metric t) J := by
  intro p x hx
  have h := AncientFlow.positive_bisec_self hk hb ht (hr p x hx)
  unfold bisec at h
  rw [((hk t ht.le).identities p).skew x (J p x), paperRm, neg_neg, eq_inner_riem,
    (F.S.metric t).symm] at h
  exact h

end AncientKRF
end
