import FullKRF.OrientedChange

/-! # Complex-linear homotheties preserve the complex orientation -/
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

namespace FormPower
variable {d l : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 d) N}
    {K : TangentJ (𝓡 d) N} {e : M ≃ₘ⟮𝓡 n, 𝓡 d⟯ N}

omit [SigmaCompactSpace M] [T2Space N] in
theorem oriented_homothety (k : IsKahler G J) (hn : 2*l = n) (ht : 0 < t) (hs : 0 < s)
    (he : pullbackMetricCross (scaleMetric t ht H) e = scaleMetric s hs G)
    (hj : ∀ x v, mfderiv (𝓡 n) (𝓡 d) e x (J x v) =
      K (e x) (mfderiv (𝓡 n) (𝓡 d) e x v)) : Oriented k hn H K e := by
  intro x
  have h : t • pull (n := n) H K e x = s • form G J x := by
    rw [← pull_scale H K e t ht]
    ext v w
    change (scaleMetric t ht H).inner (e x)
      (K (e x) (mfderiv (𝓡 n) (𝓡 d) e x v)) (mfderiv (𝓡 n) (𝓡 d) e x w) =
      s * G.inner x (J x v) w
    rw [← hj,← pullbackMetricCross_inner,he,scaleMetric_inner]
  have hd := congrArg (density k hn x) h
  rw [density_scale,density_scale,show density k hn x (form G J x) = 1 from
    (form_power_frame k x hn).choose_spec.2,mul_one] at hd
  exact pos_of_mul_pos_right (hd.symm ▸ pow_pos hs l : 0 < t^l * density k hn x
    (pull (n := n) H K e x)) (pow_pos ht l).le

end FormPower

end Paper
end AncientKRF
end
