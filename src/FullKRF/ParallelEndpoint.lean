import FullKRF.Paper211

/-! # Continuity of parallel curvature at the final slice -/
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

open Symmetry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Family (nablaKRm04Field)
open DifferentialGeometry.RicciFlow

theorem parallel_endpoint (h : ∀ t < 0, ParallelCurvature (F.S.metric t)) :
    ParallelCurvature (F.S.metric 0) := by
  intro x
  let f := fun t => nablaKRm04NormSqIntrinsic F.S 1 t x
  have hf : ContinuousOn f (Iic 0) :=
    (Frequency.jet_joint F 1).continuousOn.comp (f := fun t => (t,x))
      (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,mem_univ _⟩)
  have hz (t : ℝ) (ht : t < 0) : f t = 0 :=
    (normSq0S_eq_zero_iff (F.S.metric t) x 5 (nablaKRm04Field F.S t 1 x)).mpr (h t ht x)
  have h0 : Tendsto f (𝓝[<] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht
                                  exact (hz t ht).symm)
  have he := tendsto_nhds_unique ((hf 0 (show (0:ℝ) ≤ 0 from le_rfl)).mono Iio_subset_Iic_self) h0
  exact (normSq0S_eq_zero_iff (F.S.metric 0) x 5 (nablaKRm04Field F.S 0 1 x)).mp he

end Paper
end AncientKRF
end
