import FullKRF.FiniteExtraction
import FullKRF.PointedModel
import FullKRF.MarkedFactors

/-! # Fixed list of factor dimensions and a fixed maximal index -/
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

structure FactorIndices (D : ∀ i, MarkedFactors (Q i).H (Q i).J m) where
  σ : ℕ → ℕ
  strict : StrictMono σ
  k : ℕ
  dim : Fin k → ℕ
  idx : ∀ i, Fin k ≃ Fin (D (σ i)).count
  fixed : ∀ i j, ((D (σ i)).B (idx i j)).d = dim j
  top : Fin k
  maximal : ∀ i, idx i top = (D (σ i)).top

theorem fixed_indices (D : ∀ i, MarkedFactors (Q i).H (Q i).J m) :
    Nonempty (FactorIndices D) := by
  let f : ℕ → Fin (m+1) := fun i => ⟨(D i).count,Nat.lt_succ_of_le (D i).card⟩
  obtain ⟨σ,k,hσ,hk⟩ := constant_subsequence f
  let e (i : ℕ) : Fin k.val ≃ Fin (D (σ i)).count :=
    finCongr (congrArg Fin.val (hk i)).symm
  let l (i : ℕ) (j : Fin k.val) : Fin (2*m+1) :=
    ⟨((D (σ i)).B (e i j)).d,Nat.lt_succ_of_le ((D (σ i)).einstein (e i j)).upper⟩
  let w (i : ℕ) := (e i).symm (D (σ i)).top
  obtain ⟨τ,⟨s,a⟩,hτ,h⟩ := constant_subsequence (fun i => (l i,w i))
  refine ⟨⟨σ ∘ τ,hσ.comp hτ,k.val,fun j => (s j).val,fun i => e (τ i),?_,a,?_⟩⟩
  · intro i j
    exact congrArg Fin.val (congrFun (congrArg Prod.fst (h i)) j)
  · intro i
    have ha : (e (τ i)).symm (D (σ (τ i))).top = a := congrArg Prod.snd (h i)
    rw [← ha]
    exact (e (τ i)).apply_symm_apply _

namespace FactorIndices
variable {D : ∀ i, MarkedFactors (Q i).H (Q i).J m}

def subseq (I : FactorIndices D) {τ : ℕ → ℕ} (h : StrictMono τ) : FactorIndices D where
  σ := I.σ ∘ τ
  strict := I.strict.comp h
  k := I.k
  dim := I.dim
  idx i := I.idx (τ i)
  fixed i := I.fixed (τ i)
  top := I.top
  maximal i := I.maximal (τ i)

end FactorIndices

end Paper
end AncientKRF
end
