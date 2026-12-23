import FullKRF.ProjectedChart
import FullKRF.FactorScales

/-! # Pointed comparison maps with the original marked factors as targets -/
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

abbrev src (i : ℕ) := Q (c.I.σ i)
abbrev data (i : ℕ) := D (c.I.σ i)
abbrev leaf (i : ℕ) (j : Fin c.I.k) := (c.data i).B (c.I.idx i j)
abbrev projection (i : ℕ) (j : Fin c.I.k) := (c.data i).proj (c.I.idx i j)

def φ (i : ℕ) (j : Fin c.I.k) :
    PartialDiffeomorph (𝓡 (c.I.dim j)) (𝓡 (c.leaf i j).d) (c.L j).X (c.leaf i j).X ∞ :=
  MarkedFactors.transportChart (c.marked _) (c.flows _) (c.src i).p (c.I.idx i j)
    (c.I.fixed i j) ((c.conv j).chart i)

theorem domain (i : ℕ) (j : Fin c.I.k) :
    (c.φ i j).source = ((c.conv j).chart i).source :=
  MarkedFactors.transport_source (c.marked _) (c.flows _) (c.src i).p (c.I.idx i j)
    (c.I.fixed i j) ((c.conv j).chart i)

theorem center (i : ℕ) (j : Fin c.I.k) :
    c.φ i j (c.L j).p = c.projection i j (c.src i).p :=
  MarkedFactors.transport_center (c.marked _) (c.flows _) (c.src i).p (c.I.idx i j)
    (c.I.fixed i j) ((c.conv j).chart i) ((c.conv j).center i)

theorem base (i : ℕ) (j : Fin c.I.k) : (c.L j).p ∈ (c.φ i j).source := by
  rw [c.domain]
  exact (c.conv j).base i

theorem ball {R : ℝ} (hR : 0 < R) :
    ∀ᶠ i in atTop, ∀ j, ∀ x ∈ riemannianClosedBallOf (c.src i).H (c.src i).p R,
      c.projection i j x ∈ (c.φ i j).target := by
  refine eventually_all.mpr (fun j => ?_)
  filter_upwards [(c.conv j).targets R hR] with i hi x hx
  apply MarkedFactors.transport_target (c.marked _) (c.flows _) (c.src i).p (c.I.idx i j)
    (c.I.fixed i j) ((c.conv j).chart i) hi
  change riemannianEDistOf (c.src i).H (c.src i).p x ≤ _ at hx
  rw [(c.leaf i j).dist] at hx
  exact (riemannianEDistOf_fst_le_prod _ _ _ _).trans hx

end Factorwise

end Paper
end AncientKRF
end
