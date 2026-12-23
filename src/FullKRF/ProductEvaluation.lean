import FullKRF.ProductDerivative

/-! # The component differential in the tangent model is ordinary evaluation -/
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

abbrev compactModel := ModelWithCorners.pi (fun j => 𝓡 (c.I.dim j))
abbrev X := ∀ j, (c.L j).X
abbrev V := ∀ j, EuclideanSpace ℝ (Fin (c.I.dim j))

theorem evaluation (j : Fin c.I.k) (x : c.X) :
    HasMFDerivAt c.compactModel (𝓡 (c.I.dim j)) (fun y : c.X => y j) x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun k => EuclideanSpace ℝ (Fin (c.I.dim k))) j) := by
  refine ⟨(continuous_apply j).continuousAt,?_⟩
  let L : c.V →L[ℝ] EuclideanSpace ℝ (Fin (c.I.dim j)) := ContinuousLinearMap.proj j
  have he : ∀ᶠ y in 𝓝[range c.compactModel] (extChartAt c.compactModel x x),
      (extChartAt (𝓡 (c.I.dim j)) (x j) ∘ (fun y : c.X => y j) ∘
        (extChartAt c.compactModel x).symm) y = L y := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with y hy
    apply (extChartAt (𝓡 (c.I.dim j)) _).right_inv
    exact ⟨trivial,hy.2 j (mem_univ _)⟩
  apply HasFDerivWithinAt.congr_of_eventuallyEq L.hasFDerivAt.hasFDerivWithinAt he
  exact (extChartAt (𝓡 (c.I.dim j)) (x j)).right_inv
    ((extChartAt (𝓡 (c.I.dim j)) (x j)).map_source (mem_extChartAt_source _))

theorem component_eq (j : Fin c.I.k) (x : c.W) (v : TangentSpace c.model x) :
    c.component j x v = v.1 j := by
  let f := fun y : c.X => y j
  change mfderiv c.model (𝓡 (c.I.dim j)) (f ∘ Prod.fst) x v = _
  have h : MDifferentiableAt c.model c.compactModel Prod.fst x := mdifferentiableAt_fst
  rw [mfderiv_comp x (c.evaluation j x.1).mdifferentiableAt h,
    (c.evaluation j x.1).mfderiv,mfderiv_fst]
  rfl

end Factorwise

end Paper
end AncientKRF
end
