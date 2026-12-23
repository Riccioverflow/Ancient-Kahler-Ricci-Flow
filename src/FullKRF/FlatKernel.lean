import FullKRF.FlatProjection
import FullKRF.TangentOperator
import FullKRF.RealFlatModel

/-! # The Euclidean factor projection kills every ambient curvature value -/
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

open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
open CurvatureTrace CompactBlock Whole
namespace KahlerPresentation
variable {m : ℕ} (P : KahlerPresentation F J m)
    (nc : F.Noncollapsed κ) (hs : ∀ x, F.S.scalar 0 x = 1)

include nc hs in
theorem flat_zero (x : M) (u v w : TangentSpace (𝓡 n) x) :
    mfderiv (𝓡 n) 𝓘(ℝ,CSpace (m-P.k)) P.flat x (operator (F.S.metric 0) x u v w) = 0 := by
  let I := (𝓡 (2*P.k)).prod 𝓘(ℝ,CSpace (m-P.k))
  have hg : pullbackMetricCross ((P.A.flow.S.metric 0).prod euclideanMetric) P.e.symm =
      F.S.metric 0 := by
    rw [← P.metric 0 le_rfl,pullbackMetricCross_trans,Diffeomorph.symm_trans_self,
      pullbackMetricCross_refl]
  have h (a : TangentSpace (𝓡 n) x) :
      mfderiv (𝓡 n) I P.e.symm x a =
        (mfderiv (𝓡 n) (𝓡 (P.block nc hs).d) (P.place nc hs).proj x a,
          mfderiv (𝓡 n) 𝓘(ℝ,CSpace (m-P.k)) P.flat x a) :=
    DFunLike.congr_fun (mfderiv_prodMk ((P.compact_smooth nc hs).mdifferentiableAt (by simp))
      (P.flat_smooth.mdifferentiableAt (by simp))) a
  have hr := riemannOp_pullbackMetricCross ((P.A.flow.S.metric 0).prod euclideanMetric)
    P.e.symm x u v w
  rw [hg,riemannOp_productMetric,h] at hr
  exact (congrArg Prod.snd hr).trans
    (FlatModel.curvature_zero euclideanMetric_metricRm04At_eq_zero _ _ _ _)

end KahlerPresentation

end Paper
end AncientKRF
end
