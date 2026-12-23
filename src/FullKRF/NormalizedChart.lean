import FullKRF.PointedModel
import FullKRF.ModelChart

/-! # The model comparison is independent of a preliminary constant rescaling -/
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
variable {x : M} {m : ℕ} {ε q : ℝ}

def NearModel (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M) (x : M)
    (m : ℕ) (κ ε : ℝ) : Prop :=
  ∃ P : PointedModel.{u} n m κ, ∃ η ≤ ε, KahlerClose G J x P.H P.J P.p η

omit [T2Space M] [SigmaCompactSpace M] in
theorem double_scale (hq : 0 < q) (hx : 0 < metricScalarAt G x)
    (hp : 0 < metricScalarAt (scaleMetric q hq G) x) :
    scaleMetric (metricScalarAt (scaleMetric q hq G) x) hp (scaleMetric q hq G) =
      scaleMetric (metricScalarAt G x) hx G := by
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  rw [scaleMetric_inner,scaleMetric_inner,scaleMetric_inner,scalar_scale]
  field_simp

omit [SigmaCompactSpace M] in
theorem NearModel.chart (hq : 0 < q) (hx : 0 < metricScalarAt G x)
    (h : NearModel (scaleMetric (metricScalarAt G x) hx G) J x m κ ε) :
    Nonempty (ModelChart (scaleMetric q hq G) J x m κ ε) := by
  have hp : 0 < metricScalarAt (scaleMetric q hq G) x := by
    rw [scalar_scale]
    exact mul_pos (inv_pos.mpr hq) hx
  rw [← double_scale hq hx hp] at h
  obtain ⟨P,η,hη,_,hk,C,hC⟩ := h
  exact ⟨{ positive := hp, Y := P.X, H := P.H, K := P.J, model := P.model, kahler := hk,
           y := P.p, η := η, le := hη, C := C, error := hC }⟩

end Paper
end AncientKRF
end
