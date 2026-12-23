import FullKRF.PointedTypes
import FullKRF.AlignedPair

/-! # Simultaneously fixing the normalized pointed holomorphic type of every marked compact factor -/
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


variable {m : ℕ} {Q : ℕ → PointedModel.{u} n m κ}
    {D : ∀ i, MarkedFactors (Q i).H (Q i).J m}

namespace Aligned
variable (A : Aligned Q D)

abbrev factor (j : Fin A.k) (i : ℕ) : PointedFactor.{u} (A.dim j) A.b :=
  MarkedFactors.factorAt (A.marked i) (A.flows i) (Q i).p (A.idx i j) (A.fixed i j)

abbrev sub {σ : ℕ → ℕ} (h : StrictMono σ) :
    Aligned (Q ∘ σ) (fun i => D (σ i)) := A.asFactorwise.align h

def Fixed : Prop := ∀ j i l, Nonempty ((A.factor j l).Identification (A.factor j i))

theorem fix_types : ∃ σ : ℕ → ℕ, ∃ h : StrictMono σ, (A.sub h).Fixed := by
  choose I hI f hf using fun j => PointedFactor.finite_types (A.factor j)
  let : ∀ j, Finite (I j) := hI
  obtain ⟨σ,w,hσ,hw⟩ := constant_subsequence (fun i j => f j i)
  refine ⟨σ,hσ,fun j i l => ?_⟩
  exact hf j (σ l) (σ i) (congrFun ((hw l).trans (hw i).symm) j)

theorem Fixed.subseq {A : Aligned Q D} (hA : A.Fixed) {σ : ℕ → ℕ} (h : StrictMono σ) :
    (A.sub h).Fixed := fun j i l => hA j (σ i) (σ l)

end Aligned

end Paper
end AncientKRF
end
