import FullKRF.MarkedChart
import FullKRF.MovingBalls

/-! # Transition maps and ambient basepoints for pairs of comparison charts -/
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

namespace PointedComparison
omit [SigmaCompactSpace M]
variable {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {x : M} {y : N} {ε r R L : ℝ}
    {C : PointedComparison G x H y ε}

theorem Stretch.mono (h : C.Stretch r) (hr : 0 ≤ r) (hle : r ≤ R) : C.Stretch R := by
  intro z v
  refine (h z v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hle 2) ?_)
  exact metric_inner_self_nonneg _ _ _

end PointedComparison

namespace MarkedChart
omit [SigmaCompactSpace M]
variable {m : ℕ} {ε : ℝ} {x y z : M}
    (P : MarkedChart G J x m κ ε) (Q : MarkedChart G J y m κ ε)

abbrev image (z : M) := P.D.C.ambient z
abbrev back (u : P.D.Y) := P.D.C.ambient.symm u
abbrev normMetric := scaleMetric (metricScalarAt G x) P.D.positive G

def transition : PartialDiffeomorph (𝓡 n) (𝓡 n) P.D.Y Q.D.Y ∞ :=
  P.D.C.ambient.symm.trans Q.D.C.ambient

theorem back_image (hz : z ∈ P.W) : P.back (P.image z) = z :=
  P.D.C.ambient.left_inv (show z ∈ P.D.C.U from hz.choose)

theorem transition_apply (u : P.D.Y) :
    P.transition Q u = Q.image (P.back u) := rfl

theorem transition_center (hz : z ∈ P.W) :
    P.transition Q (P.image z) = Q.image z := by
  rw [transition_apply,P.back_image hz]

theorem image_mem (hz : z ∈ P.W) : P.image z ∈ P.D.C.V :=
  P.D.C.ambient.map_source (show z ∈ P.D.C.U from hz.choose)

theorem transition_symm : (P.transition Q).symm = Q.transition P := rfl

end MarkedChart

end Paper
end AncientKRF
end
