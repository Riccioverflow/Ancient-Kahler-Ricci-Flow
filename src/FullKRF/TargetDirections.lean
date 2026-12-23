import FullKRF.AlignedDirections
import FullKRF.NoLoss

/-! # For every nonflat source direction at least one compact projection has a nonzero limit -/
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
theorem survives (j : Fin A.k)
    (f : ∀ k : Fin B.k, Space (A.dim j) →ₗ[ℝ] Space (B.dim k))
    (hf : ∀ k, Converges (dir A hA j) (dir B hB k) (f k) l)
    (hn : (A.L j).scalar ≠ 0) : ∃ k, f k ≠ 0 := by
  by_contra! hz
  apply no_loss (dir A hA j) H ((A.scales j).mono_left hl) hn
  intro x y z
  let u := fun i => (dir A hA j i).L x
  let v := fun i => (dir A hA j i).L y
  let w := fun i => (dir A hA j i).L z
  let m' := fun i => (q' i).jet.R (u i) (v i) (w i)
  have h (k : Fin B.k) : Tendsto (fun i => (dir B hB k i).P (m' i)) l (𝓝 0) :=
    projection_null (dir A hA j) (dir B hB k) (by rw [← hz k]; exact hf k)
      ((B.scales k).mono_left hl) x y z
  have ht := tendsto_finsetSum Finset.univ fun k _ =>
    form_limit (B.ref k).unitForm (h k) (h k)
  simp only [map_zero,Finset.sum_const_zero] at ht
  exact ht.congr' (Eventually.of_forall fun i => (sum_curv B hB i (u i) (v i) (w i)).symm)

end ChartPoint
end Overlap

end Paper
end AncientKRF
end
