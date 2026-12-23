import FullKRF.ProductTensor
import FullKRF.ProductRotation
import FullKRF.ProductEvaluation

/-! # Exact pullback identities in product coordinates on a neighborhood of each compact set -/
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

def Jblocks (i : ℕ) (x : c.W) (v : TangentSpace c.model x) : TangentSpace c.model x :=
  (fun j => (c.conv j).L i (x.1 j) (v.1 j),Complex.I • v.2)

def Pullbacks (i : ℕ) (x : c.W) : Prop :=
  (∀ v w : TangentSpace c.model x,
    (c.src i).H.inner (c.forward i x) (c.deriv i x v) (c.deriv i x w) =
    (∑ j, ((c.conv j).G i).inner (x.1 j) (v.1 j) (w.1 j)) + euclideanMetric.inner x.2 v.2 w.2) ∧
  ∀ v : TangentSpace c.model x, c.deriv i x (c.Jblocks i x v) =
    (c.src i).J (c.forward i x) (c.deriv i x v)

theorem identities {i : ℕ} {x : c.W} (hx : x ∈ (c.chart i).source)
    (h : ∀ j, c.Agrees i j (x.1 j)) : c.Pullbacks i x := by
  constructor
  · intro v w
    simpa only [metricBlock,c.component_eq] using c.pull_metric hx h v w
  · intro v
    obtain ⟨w,⟨hr,he,hj⟩,_⟩ := c.pull_complex hx h v
    have hw : w = c.Jblocks i x v := by
      refine Prod.ext (funext (fun j => ?_)) he
      have h' := hj j
      rw [c.component_eq,c.component_eq] at h'
      exact h'
    rw [← hw]
    exact hr

theorem product_pullbacks {K : Set c.W} (hk : IsCompact K) :
    ∀ᶠ i in atTop, ∃ U : Set c.W, IsOpen U ∧ K ⊆ U ∧ U ⊆ (c.productChart i).source ∧
      ∀ x ∈ U, c.Pullbacks i x := by
  filter_upwards [c.exhaust hk] with i hi
  obtain ⟨U,ho,hs,hd,h⟩ := hi
  exact ⟨U,ho,hs,hd,fun x hx => c.identities (hd hx) (h x hx)⟩

end Factorwise

end Paper
end AncientKRF
end
