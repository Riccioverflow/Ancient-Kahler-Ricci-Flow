import FullKRF.ProductAssembly

/-! # The product comparison on the fixed space of limit factors -/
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

abbrev W := (∀ j, (c.L j).X) × CSpace c.flatDim

abbrev model := (ModelWithCorners.pi (fun j => 𝓡 (c.I.dim j))).prod 𝓘(ℝ,CSpace c.flatDim)

def origin : c.W := (fun j => (c.L j).p,0)

def forward (i : ℕ) (x : c.W) : (c.src i).X :=
  c.assemble i (fun j => c.φ i j (x.1 j)) (x.2 + (c.coord i).z (c.src i).p)

def inverse (i : ℕ) (y : (c.src i).X) : c.W :=
  (fun j => (c.φ i j).symm (c.projection i j y),
    (c.coord i).z y - (c.coord i).z (c.src i).p)

theorem forward_flat (i : ℕ) (x : c.W) :
    (c.coord i).z (c.forward i x) = x.2 + (c.coord i).z (c.src i).p :=
  c.assembled_flat i _ _

theorem forward_proj (i : ℕ) (x : c.W) (j : Fin c.I.k) :
    c.projection i j (c.forward i x) = c.φ i j (x.1 j) :=
  c.assembled_proj i _ _ j

theorem forward_base (i : ℕ) : c.forward i c.origin = (c.src i).p := by
  apply c.unique
  · rw [c.forward_flat]
    exact zero_add _
  · intro j
    exact (c.forward_proj i _ j).trans (c.center i j)

def chart (i : ℕ) : PartialEquiv c.W (c.src i).X where
  toFun := c.forward i
  invFun := c.inverse i
  source := {x | ∀ j, x.1 j ∈ (c.φ i j).source}
  target := {y | ∀ j, c.projection i j y ∈ (c.φ i j).target}
  map_source' x hx j := by
    rw [c.forward_proj]
    exact (c.φ i j).map_source (hx j)
  map_target' y hy j := (c.φ i j).map_target (hy j)
  left_inv' x hx := by
    apply Prod.ext
    · funext j
      change (c.φ i j).symm (c.projection i j (c.forward i x)) = _
      rw [c.forward_proj]
      exact (c.φ i j).left_inv (hx j)
    · change (c.coord i).z (c.forward i x) - _ = _
      rw [c.forward_flat,add_sub_cancel_right]
  right_inv' y hy := by
    apply c.unique
    · rw [c.forward_flat]
      exact sub_add_cancel _ _
    · intro j
      rw [c.forward_proj]
      exact (c.φ i j).right_inv (hy j)

theorem open_domain (i : ℕ) : IsOpen (c.chart i).source := by
  change IsOpen {x : c.W | ∀ j, x.1 j ∈ (c.φ i j).source}
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    (c.φ i j).open_source.preimage ((continuous_apply j).comp continuous_fst)

theorem open_range (i : ℕ) : IsOpen (c.chart i).target := by
  change IsOpen {x : (c.src i).X | ∀ j, c.projection i j x ∈ (c.φ i j).target}
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    (c.φ i j).open_target.preimage ((c.data i).proj_smooth (c.I.idx i j)).continuous

end Factorwise

end Paper
end AncientKRF
end
