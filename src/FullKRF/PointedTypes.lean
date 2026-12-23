import FullKRF.FactorFrame
import FullKRF.FiniteUnitary

/-! # Pointed holomorphic isometry types of normalized compact factors in a fixed dimension -/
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

open CurvatureTrace Rigidity
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace PointedFactor


theorem finite_types (Q : ℕ → PointedFactor.{u} n κ) :
    ∃ (I : Type) (_ : Finite I) (f : ℕ → I),
      ∀ i j, f i = f j → Nonempty (Identification (Q i) (Q j)) := by
  have hn : 0 < n := by have := (Q 0).lower; omega
  have he (i : ℕ) : ∃ e : Module.Basis (Fin (Module.finrank ℝ (Space n))) ℝ (Space n),
      ∀ a b, (Q i).unitForm (e a) (e b) = if a = b then 1 else 0 :=
    Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (Q i).unitMetric (Q i).p
  have hs (i : ℕ) : Simple (Q i).curv := by
    change Simple (operator (Q i).unitMetric (Q i).p)
    rw [unit_operator]
    exact (Q i).simple _
  obtain ⟨I,hi,f,hf⟩ := finite_unitary (c := 1/n) (by positivity)
    (fun i => (Q i).unitForm) (fun i => (Q i).curv) (fun i => (Q i).complex)
    (fun i => metricForm_symm (Q i).unitMetric (Q i).p) (fun i => (Q i).unitMetric.pos (Q i).p)
    he (fun i => (Q i).unit_tensor (Q i).p)
    (fun i => tangent_complex (Q i).unit_kahler (Q i).p) hs
  refine ⟨I,hi,f,?_⟩
  intro i j h
  obtain ⟨L,hL,hR,hJ⟩ := hf i j h
  exact ⟨⟨L,hL,hR,hJ⟩⟩

end PointedFactor

end Paper
end AncientKRF
end
