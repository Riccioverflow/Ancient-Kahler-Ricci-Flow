import KRFRank.PairOperator
import KRFRank.PairResult
import KRFRank.NoncompactFour
import KRFPast.EveryDimension

/-! # Nonnegative curvature operator for every ancient κ-solution in complex dimension two -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}


open TwoPlanes

theorem AncientFlow.KappaSolution.operator_four (h : F.KappaSolution J κ)
    (hd : n = 4) {t : ℝ} (ht : t ≤ 0) (x : M) :
    metricAlgebraicCurvatureTensorAt (F.S.metric t) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := 𝓡 n) := by
  by_cases hc : CompactSpace M
  · have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
    exact operator_of_difference (h.kahler t ht) (h.bk t ht x) hm
      (difference_nonneg h.kahler h.bk h.typeI hm ht x)
  exact h.operator_nonnegative_four hc hd ht x

end AncientKRF
end
