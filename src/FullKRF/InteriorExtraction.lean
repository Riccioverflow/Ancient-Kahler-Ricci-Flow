import FullKRF.InteriorPair

/-! # Selecting aligned rigid models at arbitrary common points in a sequence of overlaps -/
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

open PointedFactor CurvatureTrace Rigidity
open DifferentialGeometry.Geometry.Curvature.Bounds
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace Overlap
variable {n m : ℕ} {κ ε : ℝ}

namespace Interior
variable {e : ℕ → ℝ} (q : ∀ i, Interior.{u} n m κ (e i))

abbrev leftModels := ChartPoint.alignment (fun i => (q i).src)
abbrev rightModels := ChartPoint.alignment (fun i => (q i).tgt)

theorem rigid :
    ∃ (σ : ℕ → ℕ) (_ : StrictMono σ)
      (A : leftModels (fun i => q (σ i))) (B : rightModels (fun i => q (σ i))),
      A.Fixed ∧ B.Fixed := by
  obtain ⟨c⟩ := lemma_3_5_factorwise (Q := fun i => (q i).src.model)
    (D := fun i => (q i).P.P) (fun i => (q i).marked)
  obtain ⟨d⟩ := lemma_3_5_factorwise (Q := fun i => (q (c.I.σ i)).tgt.model)
    (D := fun i => (q (c.I.σ i)).Q.P) (fun i => (q _).right)
  let A := c.align d.I.strict
  let B := d.align strictMono_id
  obtain ⟨τ,k,ha⟩ := A.fix_types
  obtain ⟨ρ,l,hb⟩ := (B.sub k).fix_types
  exact ⟨c.I.σ ∘ d.I.σ ∘ τ ∘ ρ,c.I.strict.comp (d.I.strict.comp (k.comp l)),
    (A.sub k).sub l,(B.sub k).sub l,ha.subseq l,hb⟩

end Interior
end Overlap

end Paper
end AncientKRF
end
