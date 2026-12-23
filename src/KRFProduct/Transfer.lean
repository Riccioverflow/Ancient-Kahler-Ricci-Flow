import KRFProduct.Volume
import DifferentialGeometry.Geometry.Comparison.Volume.PullbackBallVolume
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross

/-! # Invariance of the scalar-ball condition under diffeomorphism. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CompleteSpace F] {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N] [J.Boundaryless]
  {κ : ℝ}

theorem SliceNoncollapsed.cross {g : SmoothRiemannianMetric J N}
    (nc : SliceNoncollapsed g κ) (Φ : M ≃ₘ⟮I,J⟯ N) :
    SliceNoncollapsed (pullbackMetricCross g Φ) κ := by
  refine ⟨nc.1, ?_⟩
  intro x r hr hs
  have d : Module.finrank ℝ E = Module.finrank ℝ F :=
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.finrank_eq
  rw [d, Comparison.Volume.riemannianBallOf_volume_pullbackMetricCross]
  apply nc.2 _ r hr
  intro y hy
  rw [← Metric.image_riemannianBallOf_pullbackMetricCross] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  rw [← Metric.Convergence.Naturality.metricScalar_cross g Φ z]
  exact hs z hz

theorem SliceNoncollapsed.factor {g : SmoothRiemannianMetric J N}
    (nc : SliceNoncollapsed g κ) (Φ : (M × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ,ℝ),J⟯ N)
    {h : SmoothRiemannianMetric I M}
    (iso : pullbackMetricCross g Φ = h.prod (euclideanMetric (E := ℝ))) :
    SliceNoncollapsed h (κ / 2) :=
  Product.half_noncollapsed h (iso ▸ nc.cross Φ)

end AncientKRF
