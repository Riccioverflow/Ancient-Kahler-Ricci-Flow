import FullKRF.OperatorComplex
import FullKRF.RealSurfaceFlow
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.Complete
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Product
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary
import DifferentialGeometry.Geometry.Metric.Product.Completeness
import DifferentialGeometry.Geometry.Curvature.Bounds.RicciUpper

/-! # Automatic weak PIC₂ through dimension three, without any initial sign constraint -/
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

open DifferentialGeometry.RicciFlow

theorem surface_scalar_nonnegative (F : AncientFlow (𝓡 n) M) (hd : n = 2)
    (ht : t ≤ 0) (x : M) : 0 ≤ F.S.scalar t x := by
  let S := F.S.prod (SolutionFamily.const (euclideanMetric (E := ℝ)))
  have hs := isSolutionOn_prod F.S F.onPast _ (isSolutionOn_const_euclidean_real _)
  have hr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × ℝ) = 3 := by
    rw [Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self,hd]
  have hcomp (s : ℝ) (hu : s ∈ Iic t) : RiemannianMetricComplete (S.metric s) :=
    (F.complete s (le_trans hu ht)).prod euclideanMetric_complete
  have hop := curvatureOperator_nonnegative_of_complete_ancient S hs
    (Iic_subset_Iic.mpr ht) (Iio_subset_Iio ht) hcomp hr (x,0)
  have hsc := metricScalarAt_nonnegative_of_curvatureOperator_nonnegative (S.metric t) (x,0) hop
  change 0 ≤ metricScalarAt ((F.S.metric t).prod (euclideanMetric (E := ℝ))) (x,0) at hsc
  rw [metricScalarAt_productMetric,euclideanMetric_scalarCurvature,add_zero] at hsc
  exact hsc

theorem ancient_operator_le_three (F : AncientFlow (𝓡 n) M) (hd : n ≤ 3)
    (ht : t ≤ 0) (x : M) : metricAlgebraicCurvatureTensorAt (F.S.metric t) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := 𝓡 n) := by
  by_cases h3 : n = 3
  · exact curvatureOperator_nonnegative_of_complete_ancient F.S F.onPast
      (Iic_subset_Iic.mpr ht) (Iio_subset_Iio ht) (fun s hs => F.complete s (le_trans hs ht))
      (by rw [finrank_euclideanSpace_fin,h3]) x
  by_cases h2 : n = 2
  · exact mem_curvatureOperatorNonnegativeCone_of_finrank_two
      (by rw [finrank_euclideanSpace_fin,h2]) (F.S.metric t) x
      (surface_scalar_nonnegative F h2 ht x)
  have hz := metricRm04At_eq_zero_of_finrank_le_one (F.S.metric t)
    (by rw [finrank_euclideanSpace_fin]; omega) x
  apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
  intro k c v w
  simp [algebraicCurvatureOperatorQuadraticEval,metricAlgebraicCurvatureTensorAt,
    tensor04StandardAt,hz]

theorem weakPIC2_le_three (F : AncientFlow (𝓡 n) M) (hd : n ≤ 3) : WeakPIC2 F :=
  fun _ ht x => PIC2.of_operator x (ancient_operator_le_three F hd ht x)

end Paper
end AncientKRF
end
