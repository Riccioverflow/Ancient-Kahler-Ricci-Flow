import FullKRF.ShrinkAncient
import KRFRank.FieldFlow
import KRFRank.SolitonKilling
import KRFParallel.Pullback

/-! # The fixed complex structure along a compact Kähler shrinker's canonical flow -/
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
open DifferentialGeometry.RicciFlow.Soliton
open Sphere.Dolbeault Parallel
open DifferentialGeometry.Geometry.Operator

omit [SigmaCompactSpace M] in
theorem kahler_pull (h : IsKahler G J) (e : M ≃ₘ⟮(𝓡 n),(𝓡 n)⟯ M)
    (hu : ∀ x v, mfderiv (𝓡 n) (𝓡 n) e x (J x v) = J (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)) :
    IsKahler (pullbackMetric G e) J := by
  have hp (x : M) : ParallelAt (pullbackMetric G e) J x := by
    refine parallel_pullback (D := e.toPartialDiffeomorph) isOpen_univ
      (fun _ _ => trivial) (fun y _ v w => ?_) h (fun y _ v => hu y v) (mem_univ x)
    exact pullbackMetric_inner G e y v w
  refine ⟨h.square,?_,h.smooth,fun Y hY x => (hp x Y (Eventually.of_forall hY)).2⟩
  intro x v w
  rw [pullbackMetric_inner,pullbackMetric_inner,hu,hu,h.orthogonal]

namespace RicciShrinker
variable {f : C^∞⟮(𝓡 n),M;ℝ⟯}
theorem complex_gradient (h : RicciShrinker G f) (hk : IsKahler G J) :
    HolField G J (gradG G f) := by
  intro x v
  rw [Soliton.shift_gradient h.equation,Soliton.shift_gradient h.equation,
    Harnack.Steady.commute hk,map_sub,map_smul]

variable [ConnectedSpace M] [CompactSpace M] [T2Space (TangentBundle (𝓡 n) M)]

theorem holomorphic_flow (h : RicciShrinker G f) (hk : IsKahler G J) (s : ℝ) (x : M)
    (v : TangentSpace (𝓡 n) x) :
    let e := canonicalFlowDiffeomorph G f 1 h.complete h.equation s
    mfderiv (𝓡 n) (𝓡 n) e x (J x v) = J (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) := by
  let e := canonicalFlowDiffeomorph G f 1 h.complete h.equation s
  have he : (⇑e : M → M) = fieldFlow (gradG G f) s :=
    funext (canonicalFlowDiffeomorph_apply G f 1 h.complete h.equation s)
  change mfderiv (𝓡 n) (𝓡 n) e x (J x v) = J (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
  rw [he]
  exact (h.complex_gradient hk).preserves hk s x v

theorem ancient_kahler (h : RicciShrinker G f) (hk : IsKahler G J) : h.ancient.Kahler J := by
  intro t ht
  have hr := shifted_domain ht
  change IsKahler (canonicalMetricFamily G f 1 h.complete h.equation (1/2+t)) J
  rw [canonicalMetricFamily_eq _ _ _ _ _ hr,canonicalMetric]
  exact kahler_pull (hk.scale _) _ (h.holomorphic_flow hk _)

end RicciShrinker

end Paper
end AncientKRF
end
