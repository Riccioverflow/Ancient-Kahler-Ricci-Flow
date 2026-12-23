import FullKRF.UnitScalarFactor

/-! # From a normalized tangent identification to a pointed holomorphic isometry -/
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

variable {n : ℕ} {κ b t : ℝ}

open CurvatureTrace Rigidity
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace PointedFactor
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)


variable {k : ℕ} (A : PointedFactor.{u} n κ) (D : PointedFactor.{u} k b)

def unitForm : LinearMap.BilinForm ℝ (Space n) := metricForm A.unitMetric A.p
def curv : Operator (Space n) := operator A.unitMetric A.p
def complex : Module.End ℝ (Space n) := A.J A.p

structure Identification where
  L : Space n ≃ₗ[ℝ] Space k
  metric : ∀ x y, D.unitForm (L x) (L y) = A.unitForm x y
  curvature : ∀ x y z, L (A.curv x y z) = D.curv (L x) (L y) (L z)
  hol : ∀ x, L (A.complex x) = D.complex (L x)

variable {A D}
theorem Identification.global (U : Identification A D) :
    ∃ f : A.X ≃ₘ⟮𝓡 n,𝓡 k⟯ D.X, f A.p = D.p ∧
      (∀ v : Space n, mfderiv (𝓡 n) (𝓡 k) f A.p v = U.L v) ∧
      pullbackMetricCross D.unitMetric f = A.unitMetric ∧
      ∀ x v, mfderiv (𝓡 n) (𝓡 k) f x (A.J x v) = D.J (f x) (mfderiv (𝓡 n) (𝓡 k) f x v) := by
  have hk : n = k := by simpa only [Space,finrank_euclideanSpace_fin] using U.L.finrank_eq
  subst k
  let : NeZero n := A.nz
  let : SimplyConnectedSpace A.X := A.block.simply
  let : SimplyConnectedSpace D.X := D.block.simply
  have hr (x y z : Space n) : Symmetry.radial D.unitMetric D.p (U.L x) (U.L y) (U.L z) =
      Symmetry.radial A.unitMetric A.p x y z := by
    change D.unitForm (U.L x) (D.curv (U.L y) (U.L z) (U.L z)) = A.unitForm x (A.curv y z z)
    rw [← U.curvature,U.metric]
  obtain ⟨f,hp,hd,hm,hj⟩ := Cross.kahler_cartan (p := A.p) (q := D.p)
    A.unit_parallel.radial D.unit_parallel.radial A.unit_kahler D.unit_kahler
    U.L.toContinuousLinearEquiv U.metric hr U.hol
  exact ⟨f,hp,fun v => DFunLike.congr_fun hd v,hm,hj⟩

end PointedFactor

end Paper
end AncientKRF
end
