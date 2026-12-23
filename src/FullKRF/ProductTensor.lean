import FullKRF.ProductDerivative

/-! # The pullback metric is the direct sum of the converging compact blocks and the Euclidean block -/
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

variable {i : ℕ} {x : c.W}

theorem part_metric (hx : x ∈ (c.chart i).source) (j : Fin c.I.k)
    (h : c.Agrees i j (x.1 j)) (v w : TangentSpace c.model x) :
    (c.data i).part (c.I.idx i j) (c.forward i x) (c.deriv i x v) (c.deriv i x w) =
      ((c.conv j).G i).inner (x.1 j) (c.component j x v) (c.component j x w) := by
  change (c.leaf i j).g.inner (c.projection i j (c.forward i x))
    (mfderiv (𝓡 n) (𝓡 (c.leaf i j).d) (c.projection i j) (c.forward i x) (c.deriv i x v))
    (mfderiv (𝓡 n) (𝓡 (c.leaf i j).d) (c.projection i j) (c.forward i x) (c.deriv i x w)) = _
  rw [c.deriv_component hx j v,c.deriv_component hx j w,c.forward_proj]
  exact (h.1 _ _).symm

def metricBlock (i : ℕ) (x : c.W) (v w : TangentSpace c.model x) :=
  (∑ j, ((c.conv j).G i).inner (x.1 j) (c.component j x v) (c.component j x w)) +
    euclideanMetric.inner x.2 v.2 w.2

theorem pull_metric (hx : x ∈ (c.chart i).source)
    (h : ∀ j, c.Agrees i j (x.1 j)) (v w : TangentSpace c.model x) :
    (c.src i).H.inner (c.forward i x) (c.deriv i x v) (c.deriv i x w) =
      c.metricBlock i x v w := by
  refine ((c.coord i).metric _ _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine (Equiv.sum_comp (c.I.idx i) (fun j => (c.data i).part j (c.forward i x)
      (c.deriv i x v) (c.deriv i x w))).symm.trans ?_
    exact Finset.sum_congr rfl fun j _ => c.part_metric hx j (h j) v w
  · rw [c.deriv_flat hx v,c.deriv_flat hx w]
    rfl

end Factorwise

end Paper
end AncientKRF
end
