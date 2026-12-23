import FullKRF.MotionFinite
import FullKRF.OrthogonalGroup
import FullKRF.BoundedActions
import FullKRF.FactorDistance

/-! # The compact group for the centered covering actions of a real model -/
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
universe u v
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false


namespace RealFactor
variable {k m j l : ℕ} (A : RealFactor.{u} k) (B : RealFactor.{v} j)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

open Conjugacy


abbrev compactGroup :=
  let := inducedMetricSpace A.g
  A.X ≃ᵢ A.X

abbrev rotations (m : ℕ) := A.compactGroup ×
  (EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))

theorem compact_finite_actions : FiniteActions A.compactGroup := by
  let := inducedMetricSpace A.g
  rcases A.dim with h|h
  · let : Subsingleton A.X := singleton_of_dim_zero h
    intro Γ _ _
    exact ⟨1,fun _ => 0,fun ρ σ _ => ⟨1,fun i => IsometryEquiv.ext fun _ => Subsingleton.elim _ _⟩⟩
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin k))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let : RiemannianBundle (fun x : A.X => TangentSpace (𝓡 k) x) := ⟨A.g.toRiemannianMetric⟩
  obtain ⟨hi,hE,hc⟩ := inducedMetricSpace_riemannian A.g
  exact Motion.finite_isometry_actions A.g hE

theorem rotations_finite_actions (m : ℕ) : FiniteActions (A.rotations m) :=
  A.compact_finite_actions.prod (Linear.expansion (EuclideanSpace ℝ (Fin m))).finite_actions

def rotate (a : A.rotations m) : A.total m ≃ A.total m :=
  let := inducedMetricSpace A.g
  a.1.toEquiv.prodCongr a.2.toEquiv

theorem rotate_apply (a : A.rotations m) (p : A.total m) :
    A.rotate a p = (a.1 p.1,a.2 p.2) := rfl

theorem rotate_mul (a b : A.rotations m) (p : A.total m) :
    A.rotate (a*b) p = A.rotate a (A.rotate b p) := rfl

theorem rotate_inv (a : A.rotations m) :
    A.rotate a⁻¹ = (A.rotate a).symm := rfl

end RealFactor

end Paper
end AncientKRF
end
