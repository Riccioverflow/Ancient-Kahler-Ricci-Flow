import FullKRF.Tensors
import KRFEternal.Control

/-! # Local convergence and the exact noncollapsing constant -/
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
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable [T2Space (TangentBundle (𝓡 n) M)]
variable {B : Blowups J κ}
namespace Extract
variable (c : Extract B)

/-- The pullbacks control the scalar curvature uniformly on a compact set
and distort the metric by an arbitrarily small relative amount. -/
theorem close (ht : t ≤ 0) (K : Set c.P.M) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, Volume.Close (c.S.metric t) ((B.flow (c.index i)).S.metric t)
      (c.chart i) K δ := by
  obtain ⟨G,hG,he⟩ := c.metrics ht
  let g := c.S.metric t
  have cp : MetricCPConvergenceOn K 2 G g g := hG K hK 2
  have sc := Metric.tendstoUniformlyOn_iff.mp (cp.tendstoUniformlyOn_metricScalarAt hK) δ hδ
  let m := (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)
  have hm : 0 ≤ m := by unfold m; positivity
  obtain ⟨N,hN⟩ := cp (δ/(m+1)) (by positivity)
  filter_upwards [sc,eventually_ge_atTop N,he K hK] with i hsc hi hh
  obtain ⟨U,hKU,hUs,heq⟩ := hh
  refine ⟨hKU.trans hUs,fun x hx => ⟨?_,?_⟩⟩
  · have hdist := hsc x hx
    change dist (metricScalarAt g x) (metricScalarAt (G i) x) < δ at hdist
    rw [Real.dist_eq,metricScalarAt_eq_of_partialDiffeomorph_inner (G i)
      ((B.flow (c.index i)).S.metric t) (c.chart i) U hUs heq (hKU hx)] at hdist
    change metricScalarAt ((B.flow (c.index i)).S.metric t) (c.chart i x) ≤ metricScalarAt g x + δ
    linarith [(abs_lt.mp hdist).1]
  · intro v
    have pt := CovariantDerivative.derivNorm_le_sup (I := 𝓡 n) hK (a := 0) (p := 2)
      (by decide) (G i) g g (x := x) hx
    have bound : m * metricDerivNorm 0 (G i) g g x ≤ δ := by
      refine (mul_le_mul_of_nonneg_left (pt.trans (hN i hi).le) hm).trans ?_
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity : 0 < m + 1)).mpr (by nlinarith)
    have diff := (metricQuadFormDiff_le_metricDerivNorm (G i) g g x v).trans
      (mul_le_mul_of_nonneg_right bound (metric_inner_self_nonneg g x v))
    rw [heq x (hKU hx) v v] at diff
    exact diff

theorem noncollapse_of_complete [NeZero n] (ht : t ≤ 0)
    (hc : RiemannianMetricComplete (c.S.metric t)) : SliceNoncollapsed (c.S.metric t) κ := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  exact Volume.pass _ hc (fun i => (B.flow (c.index i)).S.metric t)
    (fun i => (B.data (c.index i)).nc t ht) c.chart (c.close ht)

end Extract

end Paper
end AncientKRF
end
