import FullKRF.FactorMaps
import FullKRF.MarkedCoordinates

/-! # Common flat dimension and reconstruction in the chosen factor ordering -/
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

def flatDim : ℕ := (n - ∑ j, c.I.dim j)/2

theorem coordinates (i : ℕ) : Nonempty ((c.data i).Coordinates c.flatDim) := by
  obtain ⟨l,⟨P⟩⟩ := (c.marked (c.I.σ i)).coordinates
  have hd : ∑ j, c.I.dim j = ∑ a, ((c.data i).B a).d := by
    refine Eq.trans ?_ (Equiv.sum_comp (c.I.idx i) (fun a => ((c.data i).B a).d))
    exact Finset.sum_congr rfl fun j _ => (c.I.fixed i j).symm
  have hl : c.flatDim = l := by
    have h : (∑ a, ((c.data i).B a).d) + 2*l = n := P.dimension
    unfold flatDim
    rw [hd]
    omega
  rw [hl]
  exact ⟨P⟩

def coord (i : ℕ) : (c.data i).Coordinates c.flatDim := (c.coordinates i).some

theorem exists_point (i : ℕ) (a : ∀ j, (c.leaf i j).X) (z : CSpace c.flatDim) :
    ∃ x, (c.coord i).z x = z ∧ ∀ j, c.projection i j x = a j := by
  let P := fun k => ((c.data i).B k).X
  let b := Equiv.piCongrLeft P (c.I.idx i) a
  obtain ⟨x,hx,h⟩ := (c.coord i).onto b z
  exact ⟨x,hx,fun j => (h (c.I.idx i j)).trans (Equiv.piCongrLeft_apply_apply P (c.I.idx i) a j)⟩

theorem unique (i : ℕ) (x y : (c.src i).X)
    (hz : (c.coord i).z x = (c.coord i).z y)
    (h : ∀ j, c.projection i j x = c.projection i j y) : x = y := by
  apply (c.coord i).unique x y hz
  intro k
  obtain ⟨j,rfl⟩ := (c.I.idx i).surjective k
  exact h j

def assemble (i : ℕ) (a : ∀ j, (c.leaf i j).X) (z : CSpace c.flatDim) :=
  (c.exists_point i a z).choose

theorem assembled_flat (i : ℕ) (a : ∀ j, (c.leaf i j).X) (z : CSpace c.flatDim) :
    (c.coord i).z (c.assemble i a z) = z := (c.exists_point i a z).choose_spec.1

theorem assembled_proj (i : ℕ) (a : ∀ j, (c.leaf i j).X) (z : CSpace c.flatDim)
    (j : Fin c.I.k) : c.projection i j (c.assemble i a z) = a j :=
  (c.exists_point i a z).choose_spec.2 j

end Factorwise

end Paper
end AncientKRF
end
