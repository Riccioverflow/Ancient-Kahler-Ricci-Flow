import FullKRF.RealPositive
import FullKRF.Paper211

/-! # Scalar positivity on compact noncollapsed weak PIC₂ flows of positive dimension -/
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
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations

variable [ConnectedSpace M] [CompactSpace M] [NeZero n]

theorem RealKappa.compact_positive (h : RealKappa F κ) (t : ℝ) (ht : t < 0) (x : M) :
    0 < metricScalarAt (F.S.metric t) x := by
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  let D := RealTimeInterval.infiniteClosed 0 0 le_rfl
  let X : PointedFlowData (𝓡 n) D := { M := M, basepoint := x, S := F.S, isSolution := F.onPast }
  have nn (r : ℝ) (hr : r < 0) (y : M) : 0 ≤ F.S.scalar r y :=
    RealPropagation.RicNonneg.scalar ((h.pic r hr.le y).ricci y)
  have hsub : Icc (t-1) (t/2) ⊆ D.regular := by
    intro r hr
    show r < 0
    linarith only [hr.2,ht]
  obtain ⟨y,hy⟩ := (h.nc t ht.le).exists_positive
    (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos n)
  by_contra! hx
  have hz : F.S.scalar t x = 0 := hx.antisymm (nn t ht x)
  have vanish := scalar_slice_zero_of_nonnegative_slab X (by change ConnectedSpace M; infer_instance)
    (show t-1 < t by linarith) (show t < t/2 by linarith) hsub
    (fun r hr z => nn r (hsub hr) z) x hz
  exact hy.ne' (vanish y)

end Paper
end AncientKRF
end
