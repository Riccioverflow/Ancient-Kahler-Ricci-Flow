import FullKRF.RealTensor
import FullKRF.KahlerCartan

/-! # Tangent Kähler identities for the curvature operator in the rigidity theorem -/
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

open CurvatureTrace Rigidity
omit [SigmaCompactSpace M]

theorem tangent_complex (hk : IsKahler G J) (x : M) :
    ParallelJ (G.inner x).toBilinForm (operator G x) (J x) := by
  constructor
  · intro u v
    have h := hk.orthogonal x u (J x v)
    rw [hk.square,map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  · exact LinearMap.ext (hk.square x)
  · intro u v
    exact LinearMap.ext (fun z => (hk.commute x u v z).symm)
  intro u v
  apply LinearMap.ext
  intro z
  apply FormPower.metric_test G
  intro w
  have h := (hk.identities x).moveJ u v z w
  simp only [paperRm,eq_inner_riem,neg_neg] at h
  rw [LinearMap.add_apply,LinearMap.zero_apply,map_zero]
  rw [G.symm,map_add]
  exact add_eq_zero_iff_neg_eq.mpr h

end Paper
end AncientKRF
end
