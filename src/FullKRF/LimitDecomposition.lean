import FullKRF.FactorScales

/-! # Arbitrary limits of the compact factors are Euclidean or products of irreducible compact spaces -/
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

open CompactBlock TwoPlanes

def block (j : Fin c.I.k) (hp : 0 < (c.L j).scalar) : CompactBlock.{u} where
  d := c.I.dim j
  nz := (c.A j 0).nz
  X := (c.L j).X
  compact := (c.L j).compact hp
  F := (c.L j).F
  J := (c.L j).J
  c := c.b
  sol := (c.L j).sol

theorem split_limit (j : Fin c.I.k) :
    ((c.L j).scalar = 0 ∧ ComplexEuclidean (c.L j).F (c.L j).J (c.L j).p) ∨
    (∃ (hp : 0 < (c.L j).scalar) (S : Decomposition (c.block j hp)),
      (∑ i, (S.factor i).scalar = (c.L j).scalar) ∧
      ∀ i, NoCompactSplit (S.factor i).g ∧ SimplyConnectedSpace (S.factor i).X ∧
        CompactHermitianSymmetric (S.factor i).F (S.factor i).J) := by
  rcases (c.L j).shape with he | ⟨hp,_⟩
  · exact Or.inl he
  obtain ⟨S⟩ := (c.block j hp).decomposes
  exact Or.inr ⟨hp,S,S.scalar_sum.trans ((c.block j hp).constant (c.L j).p).symm,
    fun i => ⟨S.each i,(S.factor i).simply,(S.factor i).symmetric⟩⟩

end Factorwise

end Paper
end AncientKRF
end
