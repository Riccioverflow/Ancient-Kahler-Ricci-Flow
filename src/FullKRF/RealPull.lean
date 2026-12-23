import FullKRF.PICLimit
import FullKRF.ShrinkFinite
import KRFDescent.Curvature
import DifferentialGeometry.Geometry.Operator.Pullback
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Operations

/-! # Pullback and restriction of the real curvature cone -/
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
open DifferentialGeometry.Geometry.Operator
variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem PIC2.local_pull (q : N → M) (hq : IsLocalDiffeomorph I (𝓡 n) ∞ q)
    (x : N) (hp : PIC2 (paperRm G (q x))) :
    PIC2 (paperRm (localPullMetric G q hq) x) := by
  let D := (mfderiv I (𝓡 n) q x).toLinearMap
  have he : paperRm (localPullMetric G q hq) x =
      fun a b c d => paperRm G (q x) (D a) (D b) (D c) (D d) := by
    funext a b c d
    unfold paperRm
    rw [metricRm04StandardAt_localPullMetric]
    rfl
  rw [he]
  exact hp.pull D

theorem PIC2.line_restrict {g : SmoothRiemannianMetric I N} (x : N)
    (hp : PIC2 (paperRm (g.prod (euclideanMetric (E := ℝ))) (x,0))) :
    PIC2 (paperRm g x) := by
  let D : TangentSpace I x →ₗ[ℝ] TangentSpace (I.prod 𝓘(ℝ,ℝ)) (x,(0:ℝ)) :=
    LinearMap.inl ℝ E ℝ
  have he : paperRm g x =
      fun a b c d => paperRm (g.prod (euclideanMetric (E := ℝ))) (x,0)
        (D a) (D b) (D c) (D d) := by
    funext a b c d
    exact (Descent.paper_horizontal g x 0 a b c d).symm
  rw [he]
  exact hp.pull D

variable [SigmaCompactSpace N] {f : C^∞⟮𝓡 n,M;ℝ⟯}

theorem RicciShrinker.pull_model (h : RicciShrinker G f) (e : N ≃ₘ⟮I,𝓡 n⟯ M)
    (hp : ∀ x, PIC2 (paperRm G x)) :
    normalizedGradientRicciSoliton (pullbackMetricCross G e) (f.comp e.toContMDiffMap) ∧
    ∀ y, PIC2 (paperRm (pullbackMetricCross G e) y) := by
  have he : pullbackMetricCross G e = localPullMetric G e e.isLocalDiffeomorph := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner]
    rfl
  refine ⟨⟨RiemannianMetricComplete.pullbackCross G e h.complete,
    gradientRicciSoliton_pullbackCross h.equation e,?_⟩,?_⟩
  · intro y
    change metricScalarAt (pullbackMetricCross G e) y +
      normGradSqFun (pullbackMetricCross G e) ((⇑f) ∘ e) y = f (e y)
    rw [metricScalar_cross,he,normGradSqFun_localPull _ _ _ _ _
      (f.contMDiff.mdifferentiableAt (by simp))]
    exact h.normalized _
  · rw [he]
    exact fun y => PIC2.local_pull e e.isLocalDiffeomorph y (hp _)

end Paper
end AncientKRF
end
