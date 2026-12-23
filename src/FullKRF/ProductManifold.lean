import FullKRF.ProductDerivative

/-! # Smooth manifold structure of the finite product of limits -/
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
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : KahlerSequence.{u} n κ}


open Whole
variable {m : ℕ} {Q : ℕ → PointedModel.{u} n m κ}
    {D : ∀ i, MarkedFactors (Q i).H (Q i).J m}

namespace Factorwise
variable (c : Factorwise Q D)

theorem pi_manifold :
    IsManifold (ModelWithCorners.pi (fun j => 𝓡 (c.I.dim j))) ∞ (∀ j, (c.L j).X) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
  apply contDiffOn_pi.mpr
  intro j
  have he := (contDiffGroupoid ∞ (𝓡 (c.I.dim j))).compatible (hf j (mem_univ _)) (hg j (mem_univ _))
  have h := he.1
  simp only [contDiffPregroupoid] at h
  refine h.comp (contDiffOn_apply ℝ _ j _) ?_
  intro x hx
  exact ⟨⟨hx.1.1 j (mem_univ _),hx.1.2 j (mem_univ _)⟩,⟨x j,rfl⟩⟩

theorem manifold : IsManifold c.model ∞ c.W := by
  let := c.pi_manifold
  unfold model W
  infer_instance

end Factorwise

end Paper
end AncientKRF
end
