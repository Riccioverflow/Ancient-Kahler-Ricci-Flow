import FullKRF.RealFour
import FullKRF.ShrinkWidth
import FullKRF.SymmetricSplitting
import FullKRF.CoverCurvature
import KRFRank.ParallelScalar
import DifferentialGeometry.Geometry.Operator.Hessian.Linearity

/-! # Parallel curvature criterion for the normalized real shrinker classification -/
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

open Symmetry
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Operator

theorem CompactShrink.einstein_of_constant {k : ℕ} (C : CompactShrink.{u} k)
    (hs : ∀ x y, metricScalarAt C.g x = metricScalarAt C.g y)
    (x : C.X) (v w : TangentSpace (𝓡 k) x) :
    ricciTensor C.g x v w = 1/2 * C.g.inner x v w := by
  have he : (⇑C.ψ : C.X → ℝ) = fun _ => metricScalarAt C.g x := by
    funext y
    refine le_antisymm (C.potential_le (fun z => (hs z x).le) y) ?_
    rw [hs x y,← C.soliton.normalized y]
    exact le_add_of_nonneg_right (normGradSqFun_nonneg _ _ _)
  have hh := hessFun_mul_add_const C.g C.ψ.contMDiff 0 (metricScalarAt C.g x) x v w
  simp only [zero_mul,zero_add] at hh
  have hr := C.soliton.equation x v w
  rw [he,hh,add_zero] at hr
  exact hr

variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

omit [SigmaCompactSpace M] in
theorem ShrinkCover.parallel_factor (P : ShrinkCover G f) (h : ParallelCurvature G) :
    ParallelCurvature P.C.g := by
  rw [parallel_iff] at h ⊢
  intro x
  have hle := curvDerivNorm_le_prod P.C.g euclideanMetric 1 x (0 : EuclideanSpace ℝ (Fin P.m))
  rw [← P.pull,curvDerivNorm_localPullMetric,h] at hle
  exact le_antisymm hle (Real.sqrt_nonneg _)

theorem RicciShrinker.centered_iff_parallel [ConnectedSpace M] (h : RicciShrinker G f)
    (hp : ∀ x, PIC2 (paperRm G x)) :
    (∃ Q : RealPresentation G, Centered Q f) ↔ ParallelCurvature G := by
  constructor
  · rintro ⟨P,_⟩
    exact P.toSymmetricCover.parallel
  intro hs
  obtain ⟨P⟩ := h.cover_splitting hp
  have hh := P.parallel_factor hs
  have hg := global_of_compact_parallel P.C.soliton.complete hh
  have he := P.C.einstein_of_constant hh.scalar_constant
  exact ⟨P.toPresentation hg he,P.centered hg he⟩

end Paper
end AncientKRF
end
