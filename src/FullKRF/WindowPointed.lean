import FullKRF.WindowComplex
import KRFComplex.Diagonal

/-! # Noncompact limits and smooth convergence of the complex structures -/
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

variable {B : WindowSequence.{u} n κ}


namespace WindowExtraction
variable (c : WindowExtraction B)

theorem noncompact (hn : ∀ i, NoncompactSpace (B.M i)) : NoncompactSpace c.P.M := by
  let : Nonempty c.P.M := ⟨c.P.basepoint⟩
  apply not_compactSpace_iff.mp
  intro hc
  obtain ⟨i,hi⟩ := (c.sources isCompact_univ).exists
  let D := c.chart i
  have he : D '' univ = D.target := by
    refine Subset.antisymm (image_subset_iff.mpr (fun x hx => D.map_source (hi hx))) ?_
    exact fun x hx => ⟨D.symm x,mem_univ _,D.right_inv hx⟩
  have ho : IsOpen (D '' univ) := he.symm ▸ D.open_target
  have h := isCompact_univ.image_of_continuousOn (D.contMDiffOn.continuousOn.mono hi)
  have eu := IsClopen.eq_univ ⟨h.isClosed,ho⟩ (univ_nonempty.image D)
  rw [eu] at h
  exact (not_compactSpace_iff.mpr (hn (c.index i))) (isCompact_univ_iff.mp h)

theorem structures :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Parallel.SmoothCharts (c.pulledJ ∘ σ) c.complex := by
  let : Nonempty c.P.M := ⟨c.P.basepoint⟩
  obtain ⟨G,hG,hp⟩ := c.pulled_parallel (le_refl 0)
  exact Parallel.smooth_subsequence LinearLimit.cofinal hG (c.complex_limit) hp

end WindowExtraction

end Paper
end AncientKRF
end
