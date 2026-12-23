import FullKRF.AmbientChart
import FullKRF.PointedBalls

/-! # Near unit stretching of arbitrary balls in a chart and its inverse -/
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

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

variable {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {x : M} {y : N} {ε r R L : ℝ}

namespace PointedComparison
omit [SigmaCompactSpace M]
variable (C : PointedComparison G x H y ε)

theorem stretch_ball (hL : 0 < L) (hs : C.Stretch L)
    {p : M} (hp : p ∈ C.U) (hu : riemannianBallOf G p r ⊆ C.U) :
    MapsTo C.ambient (riemannianBallOf G p r) (riemannianBallOf H (C.ambient p) (L*r)) := by
  intro q hq
  let a : C.U := ⟨p,hp⟩
  let b : C.U := ⟨q,hu hq⟩
  have hm : b ∈ riemannianBallOf C.reference a r :=
    Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset G C.U a b hu hq
  have hb := Metric.riemannianBallOf_subset_of_inner_le_mul C.reference C.pulled a
    (r := r) (sq_pos_of_pos hL) (fun z _ v => hs z v) hm
  change riemannianEDistOf C.pulled a b < ENNReal.ofReal (Real.sqrt (L^2) * r) at hb
  rw [pulled,riemannianEDistOf_pullbackMetricCross,Real.sqrt_sq hL.le] at hb
  change C.ambient b.val ∈ riemannianBallOf H (C.ambient a.val) (L*r)
  rw [C.ambient_apply a,C.ambient_apply b]
  exact (riemannianEDistOf_le_restrictOpen H C.V (C.φ a) (C.φ b)).trans_lt hb

theorem stretch_symm_ball (hL : 0 < L) (hs : C.reverse.Stretch L)
    {p : N} (hp : p ∈ C.V) (hu : riemannianBallOf H p r ⊆ C.V) :
    MapsTo C.ambient.symm (riemannianBallOf H p r) (riemannianBallOf G (C.ambient.symm p) (L*r)) := by
  intro q hq
  have h := C.reverse.stretch_ball hL hs hp hu hq
  have hsym (z : C.V) : C.reverse.ambient z.val = C.ambient.symm z.val :=
    (C.reverse.ambient_apply z).trans (C.ambient_symm z).symm
  rw [← hsym ⟨p,hp⟩,← hsym ⟨q,hu hq⟩]
  exact h

end PointedComparison

end Paper
end AncientKRF
end
