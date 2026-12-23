import FullKRF.TargetDirections

/-! # Pointwise injection of all nonflat directions for pairs of related model charts -/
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
open TensorNorm
namespace ChartPoint
variable {e : ℕ → ℝ} {q : ∀ i, ChartPoint.{u} n m κ (e i)}
    (A : alignment q) (hA : A.Fixed)
    {q' : ∀ i, ChartPoint.{u} n m κ (e i)}
    (B : alignment q') (hB : B.Fixed)
    {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop)
    (H : Jet.Related (fun i => (q i).jet) (fun i => (q' i).jet) l)
open Jet


include H hl in
theorem components :
    ∃ D : A.Components B, ∀ j k, Converges (dir A hA j) (dir B hB k) (D.d j k).f l := by
  choose f hf using fun j k => component_limit (dir A hA j) (dir B hB k) H
  choose g hg using fun j k => component_limit (dir B hB k) (dir A hA j) H.symm
  let d (j : Fin A.k) (k : Fin B.k) :=
    projectionLimit (dir A hA j) (dir B hB k) H (hf j k) (hg j k)
      ((A.scales j).mono_left hl) ((B.scales k).mono_left hl)
  refine ⟨⟨d,?_,?_,?_⟩,hf⟩
  · intro j
    exact survives A hA B hB hl H j (f j) (hf j)
  · intro i k hne j
    exact mixed_limit (dir A hA i) (dir B hB j) (dir A hA k) H
      (hf i j) (hf k j) ((B.scales j).mono_left hl) (different A hA i k hne)
  · intro j k
    exact hol_limit _ _ H (hf j k)

include H hl in
theorem assignment :
    ∃ F : A.Assignment B, ∀ j : A.Active,
      Converges (dir A hA j) (dir B hB (F.f j)) (F.U j).L.toLinearMap l := by
  obtain ⟨D,hD⟩ := components A hA B hB hl H
  obtain ⟨F,hF⟩ := D.assign
  exact ⟨F,fun j => by rw [hF]; exact hD _ _⟩

end ChartPoint
end Overlap

end Paper
end AncientKRF
end
