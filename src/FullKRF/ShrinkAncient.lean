import FullKRF.RealData
import FullKRF.PicRicciMotion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Solution

/-! # The normalized shrinker as an interior slice of an ancient flow -/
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

open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Soliton
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Metric.TensorInner
namespace RicciShrinker
variable {f : C^∞⟮𝓡 n,M;ℝ⟯} [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)]

theorem shifted_domain (ht : t ≤ 0) : (1:ℝ)/2 + t ∈ canonicalTimeDomain 1 := by
  change 0 < 1 - 1 * (1/2 + t)
  linarith

def ancient (h : RicciShrinker G f) : AncientFlow (𝓡 n) M where
  S := ⟨fun t => canonicalMetricFamily G f 1 h.complete h.equation (1/2+t)⟩
  complete _ ht := canonicalMetricFamily_complete G f 1 h.complete h.equation (shifted_domain ht)
  smooth := by
    let D := RealTimeInterval.infiniteOpen 1 0 (by norm_num)
    have hD : D.carrier ⊆ canonicalTimeDomain 1 := by
      intro t ht
      change t < 1 at ht
      change 0 < 1 - 1*t
      linarith
    let S := canonicalSolutionOn G f 1 h.complete h.equation
    have hs : IsSolutionOn S D :=
      canonicalSolutionOn_isSolutionOn G f 1 h.complete h.equation D hD
    have h0 : JointSmooth S (Iio 1) :=
      hs.smoothMetric.metricCLMSection_contMDiffOn (Set.Subset.refl _)
    have ht : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t => (1:ℝ)/2 + t) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)
    exact ContMDiffOn.comp h0
      ((ht.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (fun p hp => ⟨show 1/2 + p.1 < 1 by linarith [show p.1 ≤ 0 from hp.1],mem_univ _⟩)
  equation t ht x v w := by
    have h₁ := canonicalMetricFamily_ricciFlow G f 1 h.complete h.equation (shifted_domain ht) x v w
    have h₂ := h₁.comp t ((hasDerivAt_id' t).const_add (1/2))
    rw [mul_one,← metricRicciAt_apply_eq_ricciTensor] at h₂
    exact h₂.hasDerivWithinAt

theorem ancient_slice (h : RicciShrinker G f) :
    h.ancient.S.metric (-(1/2)) = G := by
  change canonicalMetricFamily G f 1 h.complete h.equation (1/2 + -(1/2)) = G
  rw [add_neg_cancel,canonicalMetricFamily_zero]

end RicciShrinker

end Paper
end AncientKRF
end
