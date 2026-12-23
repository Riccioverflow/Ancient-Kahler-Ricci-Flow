import KRFFlat.Fixed
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Cross
import DifferentialGeometry.Geometry.Connection.GlobalParallelLineFamily
import DifferentialGeometry.Topology.Manifold.LinearRechart

/-! # Transporting a common parallel field between different real model spaces. -/
noncomputable section
open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
namespace AncientKRF.Product
set_option maxHeartbeats 900000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CompleteSpace F] {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

omit [CompleteSpace E] in
theorem parallel_image (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I,J⟯ N)
    (X : SmoothField I M) (h : ParallelField g X) :
    ParallelField (pullbackMetricCross g Φ.symm) (pushFwdSectionCross Φ X) := by
  intro y
  obtain ⟨x,rfl⟩ := Φ.surjective y
  intro v
  have sur : Surjective (mfderiv I J Φ x) :=
    (Φ.mfderivToContinuousLinearEquiv (x := x) (by simp)).surjective
  obtain ⟨w,rfl⟩ := sur v
  have q := metricCov_pullbackCross (pullbackMetricCross g Φ.symm) Φ X x w
  rw [pullbackMetricCross_trans, Diffeomorph.self_trans_symm, pullbackMetricCross_refl] at q
  exact q.symm.trans ((congrArg (mfderiv I J Φ x) (h x w)).trans (map_zero _))

end AncientKRF.Product
