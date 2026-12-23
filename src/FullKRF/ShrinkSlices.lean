import FullKRF.ShrinkAncient
import FullKRF.RealPull
import DifferentialGeometry.Geometry.Comparison.Volume.PullbackBallVolume

/-! # Scale-invariant slice hypotheses on the canonical ancient solution -/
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

open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.RicciFlow.Soliton

theorem pull_nc (hn : SliceNoncollapsed G κ) (e : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M) :
    SliceNoncollapsed (pullbackMetric G e) κ := by
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  refine ⟨hn.1,?_⟩
  intro x r hr ht
  have he : pullbackMetric G e = pullbackMetricCross G e := by
    apply SmoothRiemannianMetric.ext_inner
    intro p v w
    rw [pullbackMetric_inner,pullbackMetricCross_inner]
  rw [he,Comparison.Volume.riemannianBallOf_volume_pullbackMetricCross]
  refine hn.2 _ _ hr ?_
  intro y hy
  obtain ⟨p,rfl⟩ := e.surjective y
  change metricScalarAt G (e p) ≤ 1/r^2
  rw [← metricScalarAt_pullback G e p]
  apply ht
  rw [he,← Metric.preimage_riemannianBallOf_pullbackMetricCross]
  exact hy

omit [SigmaCompactSpace M] in
theorem pull_pic (hp : ∀ y, PIC2 (paperRm G y)) (e : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M) (x : M) :
    PIC2 (paperRm (pullbackMetric G e) x) := by
  have he : pullbackMetric G e = localPullMetric G e e.isLocalDiffeomorph := by
    apply SmoothRiemannianMetric.ext_inner
    intro p v w
    rw [pullbackMetric_inner,localPullMetric_inner]
  rw [he]
  exact PIC2.local_pull e e.isLocalDiffeomorph _ (hp _)

namespace RicciShrinker
variable [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)]
    {f : C^∞⟮𝓡 n,M;ℝ⟯}

theorem ancient_pic (h : RicciShrinker G f) (hp : ∀ y, PIC2 (paperRm G y)) :
    WeakPIC2 h.ancient := by
  intro t ht x
  change PIC2 (paperRm (canonicalMetricFamily G f 1 h.complete h.equation (1/2+t)) x)
  rw [canonicalMetricFamily_eq _ _ _ _ _ (shifted_domain ht),canonicalMetric]
  exact pull_pic (fun y => (hp y).scale _) _ x

theorem ancient_nc (h : RicciShrinker G f) (hn : SliceNoncollapsed G κ) :
    h.ancient.Noncollapsed κ := by
  intro t ht
  change SliceNoncollapsed (canonicalMetricFamily G f 1 h.complete h.equation (1/2+t)) κ
  rw [canonicalMetricFamily_eq _ _ _ _ _ (shifted_domain ht),canonicalMetric]
  exact pull_nc ((noncollapse_scale_iff _ _ _).mpr hn) _

end RicciShrinker

end Paper
end AncientKRF
end
