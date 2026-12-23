import FullKRF.TangentComplex
import FullKRF.ScaleIrreducible
import FullKRF.CurvatureStable

/-! # Each irreducible factor yields symmetric Einstein data and the same curvature operators on an earlier slice -/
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
omit [SigmaCompactSpace M] in
theorem operator_scale (G : SmoothRiemannianMetric (𝓡 n) M) (x : M) {a : ℝ} (ha : 0 < a) :
    operator (scaleMetric a ha G) x = operator G x := by
  ext u v w
  exact congrArg (fun R => R u v w) (riemannOp_scaleMetric a ha G x)

namespace PointedFactor

variable (A : PointedFactor.{u} n κ)

theorem tensor (x : A.X) :
    SymmetricData (A.g.inner x).toBilinForm (operator A.g x) (A.scalar/n) := by
  have h := Symmetry.nabla_zero A.block.symmetric 0 le_rfl
  refine ⟨⟨skew A.g x,anti A.g x,cyclic A.g x⟩,invariant h,?_⟩
  intro v w
  exact (trace_ricEnd A.g x v w).trans (A.einstein x v w)

theorem generates_J (x : A.X) {W : Submodule ℝ (TangentSpace (𝓡 n) x)}
    (hw : Stable (operator A.g x) W) : ∀ v ∈ W, A.J x v ∈ W := by
  have hn : 0 < n := by have := A.lower; omega
  obtain ⟨e,he⟩ := Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis A.g x
  exact (A.tensor x).stable_complex (div_pos A.positive (by positivity)).ne' e he
    (A.g.pos x) (tangent_complex (A.sol.kahler 0 le_rfl) x) hw

theorem earlier_curvature (x : A.X) :
    operator (A.F.S.metric (-1)) x = operator A.g x := by
  obtain ⟨_,ha,he⟩ := A.at_minus_one
  rw [he,operator_scale]

end PointedFactor

end Paper
end AncientKRF
end
