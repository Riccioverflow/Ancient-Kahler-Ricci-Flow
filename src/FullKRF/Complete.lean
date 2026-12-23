import FullKRF.Parallel
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison

/-! # Completeness of all limit slices and the interior ancient flow -/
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

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable [T2Space (TangentBundle (𝓡 n) M)]
variable {B : Blowups J κ}
namespace Extract
variable (c : Extract B)

theorem monotone_metric (ht : t ≤ 0) (x : c.P.M) (v : TangentSpace (𝓡 n) x) :
    (c.S.metric 0).inner x v v ≤ (c.S.metric t).inner x v v := by
  let : IsManifold (𝓡 n) 1 c.P.M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  have h := DifferentialGeometry.RicciFlow.Estimates.metric_inner_antitoneOn_of_ricci_nonnegative_interior c.S c.solves
    (a := t) (b := 0) (fun _ hr => hr.2) (fun _ hr => hr.2)
    (by
      intro r hr y w
      exact ricci_nonneg (c.kahler hr.2.le) y (c.bk hr.2.le y) w) x v
  exact h ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht

theorem complete_slice (ht : t ≤ 0) : RiemannianMetricComplete (c.S.metric t) := by
  have hc : RiemannianMetricComplete (c.S.metric 0) := by
    rw [c.zero]
    exact ⟨c.complete⟩
  exact hc.of_lower zero_lt_one (fun x v => by rw [one_mul]; exact c.monotone_metric ht x v)

/-- Place the final time at a regular point of the limit interval. -/
def interiorFlow (hb : b < 0) : AncientFlow (𝓡 n) c.P.M where
  S := ⟨fun t => c.S.metric (b + t)⟩
  complete _ ht := c.complete_slice (add_nonpos hb.le ht)
  smooth := by
    have h : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t => b + t) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)
    have hs : JointSmooth c.S (Iio 0) :=
      c.solves.smoothMetric.metricCLMSection_contMDiffOn (Set.Subset.refl _)
    exact ContMDiffOn.comp hs
      ((h.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (fun _ hy => ⟨add_neg_of_neg_of_nonpos hb hy.1,mem_univ _⟩)
  equation t ht x v w := by
    have hneg := add_neg_of_neg_of_nonpos hb ht
    have h₁ := (c.solves.equation ⟨b+t,hneg⟩ x v w).hasDerivAt (Iic_mem_nhds hneg)
    have h₂ := h₁.comp t ((hasDerivAt_id' t).const_add b)
    rw [mul_one] at h₂
    exact h₂.hasDerivWithinAt

end Extract

end Paper
end AncientKRF
end
