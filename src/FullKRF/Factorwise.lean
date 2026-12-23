import FullKRF.FactorIndices
import FullKRF.MarkedFlows
import FullKRF.ModelCompactness

/-! # One subsequence for the pointed models and all of their marked factors -/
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

namespace FactorIndices
variable (I : FactorIndices D)
  (hd : ∀ i, ProductMarking (Q i).J m κ (D i)) (h : ∀ i, (D i).HasFlows b)

def factor (j : Fin I.k) (i : ℕ) : PointedFactor.{u} (I.dim j) b :=
  MarkedFactors.factorAt (hd (I.σ i)) (h (I.σ i)) (Q (I.σ i)).p (I.idx i j) (I.fixed i j)

theorem scalar (j : Fin I.k) (i : ℕ) :
    (I.factor hd h j i).scalar = (D (I.σ i)).s (I.idx i j) :=
  MarkedFactors.factorAt_scalar (hd (I.σ i)) (h (I.σ i)) (Q (I.σ i)).p
    (I.idx i j) (I.fixed i j)

theorem scalar_sum (i : ℕ) : ∑ j, (I.factor hd h j i).scalar = 1 := by
  simp only [I.scalar]
  exact (Equiv.sum_comp (I.idx i) _).trans (D (I.σ i)).sum

end FactorIndices

/-- The same subsequence for the pointed models and every factor.
The comparison charts for an individual factor live on the actual
projected model base points. -/
structure Factorwise (Q : ℕ → PointedModel.{u} n m κ)
    (D : ∀ i, MarkedFactors (Q i).H (Q i).J m) where
  marked : ∀ i, ProductMarking (Q i).J m κ (D i)
  b : ℝ
  pos : 0 < b
  flows : ∀ i, (D i).HasFlows b
  I : FactorIndices D
  P : PointedModel.{u} n m κ
  pointed : PointedModel.Convergence Q P I.σ
  L : ∀ j, FactorLimit.{u} (I.dim j) b
  conv : ∀ j, PointedFactor.Convergence (I.factor marked flows j) (L j)

theorem lemma_3_5_factorwise (hd : ∀ i, ProductMarking (Q i).J m κ (D i)) :
    Nonempty (Factorwise Q D) := by
  have hκ : 0 < κ := by
    obtain ⟨F,_,hF,_⟩ := (Q 0).model.solution
    exact (hF.nc 0 le_rfl).1
  obtain ⟨b,hb,h⟩ := marked_noncollapse.{u} m hκ
  let H (i : ℕ) := h (hd i)
  obtain ⟨I⟩ := fixed_indices D
  obtain ⟨σ,L,hσ,hL⟩ := PointedFactor.simultaneous (I.factor hd H)
  obtain ⟨τ,P,hτ,⟨c⟩⟩ := lemma_3_5_pointed (Q ∘ I.σ ∘ σ)
  exact ⟨⟨hd,b,hb,H,(I.subseq hσ).subseq hτ,P,
    ⟨c.chart,c.base,c.center,c.targets,c.G,c.L,c.metric,c.complex,c.pull⟩,L,
    fun j => (hL j).some.subseq hτ⟩⟩


end Paper
end AncientKRF
end
