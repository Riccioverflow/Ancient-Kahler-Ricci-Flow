import FullKRF.KahlerModels
import FullKRF.ChartRegion
import FullKRF.LeafTube
import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
import DifferentialGeometry.Geometry.Metric.Ball

/-! # Pointed charts at the scalar scale and their smaller neighborhoods -/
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
variable {m : ℕ} {a e ε : ℝ} {x z : M}


/-- Comparison with an element of N(m,κ), at a positive scalar center.
The actual comparison error η can vary from point to point. -/
structure ModelChart (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (x : M) (m : ℕ) (κ ε : ℝ) where
  positive : 0 < metricScalarAt G x
  Y : Type u
  [top : TopologicalSpace Y]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
  [smooth : IsManifold (𝓡 n) ∞ Y]
  [sep : T2Space Y]
  [sigma : SigmaCompactSpace Y]
  H : SmoothRiemannianMetric (𝓡 n) Y
  K : TangentJ (𝓡 n) Y
  model : InKahlerModels H K m κ
  kahler : IsKahler H K
  y : Y
  η : ℝ
  le : η ≤ ε
  C : PointedComparison (scaleMetric (metricScalarAt G x) positive G) x H y η
  error : ∀ z : C.U, C.complexSq J K z + C.errorSq z ≤ η^2

attribute [instance] ModelChart.top ModelChart.charts ModelChart.smooth ModelChart.sep ModelChart.sigma

namespace ModelChart
omit [SigmaCompactSpace M]
variable (D : ModelChart G J x m κ ε)

theorem close (k : IsKahler G J) :
    KahlerClose (scaleMetric (metricScalarAt G x) D.positive G) J x D.H D.K D.y D.η :=
  ⟨k.scale D.positive,D.kahler,D.C,D.error⟩

theorem region_mem (P : LeafProduct D.H) {r : ℝ} (hr : 0 < r) :
    x ∈ D.C.region (P.tube D.y r) :=
  D.C.region_point (P.ball_subset_tube D.y r (mem_riemannianBallOf_self D.H D.y hr))

theorem region_nhds (P : LeafProduct D.H) {r : ℝ} (hr : 0 < r) :
    D.C.region (P.tube D.y r) ∈ 𝓝 x := by
  have ho := D.C.region_open (Metric.isOpen_riemannianBallOf D.H D.y r)
  have hm := D.C.region_point (mem_riemannianBallOf_self D.H D.y hr)
  exact mem_of_superset (ho.mem_nhds hm) (D.C.region_mono (P.ball_subset_tube D.y r))

end ModelChart

end Paper
end AncientKRF
end
