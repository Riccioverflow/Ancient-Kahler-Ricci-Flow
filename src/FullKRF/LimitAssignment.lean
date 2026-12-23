import FullKRF.RigidPair
import FullKRF.FactorProjection

/-! # Matching all nonflat limiting compact directions from their projected tangent maps -/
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

open Rigidity PointedFactor
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {m : ℕ} {Q T : ℕ → PointedModel.{u} n m κ}
    {D : ∀ i, MarkedFactors (Q i).H (Q i).J m}
    {E : ∀ i, MarkedFactors (T i).H (T i).J m}

namespace Aligned

variable (A : Aligned Q D) (C : Aligned T E)

abbrev ref (j : Fin A.k) := A.factor j 0
abbrev block (j : Fin A.k) := (A.ref j).atScale (A.L j).scalar

abbrev Active := {j : Fin A.k // (A.L j).scalar ≠ 0}

def frame (h : A.Fixed) (j : Fin A.k) (i : ℕ) : (A.ref j).Identification (A.factor j i) :=
  Classical.choice (h j i 0)

structure Components where
  d : ∀ i j, (A.block i).Projection (C.block j)
  exists_ne : ∀ i, (A.L i).scalar ≠ 0 → ∃ j, (d i j).f ≠ 0
  mixed : ∀ i k, i ≠ k → ∀ j x y z, (C.block j).R ((d i j).f x) ((d k j).f y) z = 0
  hol : ∀ i j x, (d i j).f ((A.ref i).complex x) = (C.ref j).complex ((d i j).f x)

structure Assignment where
  f : A.Active → Fin C.k
  inj : Function.Injective f
  scale : ∀ j : A.Active, (A.L j).scalar = (C.L (f j)).scalar
  U : ∀ j : A.Active, (A.ref j).Identification (C.ref (f j))

variable {A C}

theorem Components.assign (H : A.Components C) :
    ∃ F : A.Assignment C, ∀ j : A.Active, (F.U j).L.toLinearMap = (H.d j (F.f j)).f := by
  let : ∀ i : Fin A.k, NeZero (A.dim i) := fun i => (A.ref i).nz
  let : ∀ i : Fin A.k, Nontrivial (Space (A.dim i)) := fun _ => inferInstance
  have eqA (i) : (A.block i).scalar = (A.L i).scalar := atScale_scalar _ _
  obtain ⟨g,hg,hd⟩ := Rigidity.Block.select A.block C.block H.d
    (fun i h => H.exists_ne i (by rwa [eqA] at h)) H.mixed
  let e (j : A.Active) : {i // (A.block i).scalar ≠ 0} := ⟨j,by rw [eqA]; exact j.property⟩
  let f (j : A.Active) := g (e j)
  have h (j : A.Active) := identification_of_projection (H.d j (f j)) j.property
    (hd (e j)).1 (H.hol j (f j))
  choose U hU using fun j => (h j).2
  have hi : Function.Injective f :=
    fun _ _ he => Subtype.ext (congrArg (fun k : {i // (A.block i).scalar ≠ 0} => k.val) (hg he))
  exact ⟨⟨f,hi,fun j => (h j).1,U⟩,hU⟩

def Assignment.transport (F : A.Assignment C) (ha : A.Fixed) (hc : C.Fixed)
    (j : A.Active) (i : ℕ) : (A.factor j i).Identification (C.factor (F.f j) i) :=
  ((A.frame ha j i).symm.trans (F.U j)).trans (C.frame hc (F.f j) i)

end Aligned

end Paper
end AncientKRF
end
