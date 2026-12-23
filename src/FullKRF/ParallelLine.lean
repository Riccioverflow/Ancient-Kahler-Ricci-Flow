import FullKRF.ParallelDirection
import FullKRF.RealLine
import KRFRank.ModelCurvature
import DifferentialGeometry.Geometry.Metric.Product.Completeness

/-! # Descent of parallel curvature and weak PIC₂ after splitting a line -/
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
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open Product DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
attribute [local instance] LineSplit.topology LineSplit.charted LineSplit.smooth
  LineSplit.t2 LineSplit.sigma LineSplit.simply
open Symmetry
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Operator
variable [SimplyConnectedSpace M]

theorem split_parallel_line (h : ParallelCurvature G) (hc : RiemannianMetricComplete G)
    (hp : ∀ x, PIC2 (paperRm G x)) (hn : ¬ CompactSpace M)
    {d : ℕ} (hd : n = d + 1) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) N)
      (_ : IsManifold (𝓡 d) ∞ N) (_ : T2Space N) (_ : SigmaCompactSpace N)
      (_ : SimplyConnectedSpace N) (g : SmoothRiemannianMetric (𝓡 d) N)
      (e : (N × ℝ) ≃ₘ⟮(𝓡 d).prod 𝓘(ℝ,ℝ),𝓡 n⟯ M),
      ParallelCurvature g ∧ RiemannianMetricComplete g ∧ (∀ x, PIC2 (paperRm g x)) ∧
      pullbackMetricCross G e = g.prod euclideanMetric := by
  obtain ⟨X,hu⟩ := unit_of_parallel_noncompact h hc hp hn
  obtain ⟨S⟩ := split_line hu (fun _ => hc) (finrank_euclideanSpace_fin.trans hd)
  let L : MorseModel d ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [MorseModel])
  let _ := linearRechart (M := S.N) L
  have : IsManifold (𝓡 d) ∞ S.N := linearRechart_isManifold (M := S.N) L ∞
  let Φ : S.N ≃ₘ⟮𝓘(ℝ,MorseModel d),𝓡 d⟯ S.N := linearRechartDiffeomorph L ∞
  let g := pullbackMetricCross (S.h 0) Φ.symm
  let D := Product.combine S.F Φ.symm
  have hi : pullbackMetricCross G D = g.prod euclideanMetric :=
    Product.combine_iso S.F Φ.symm (S.iso 0) rfl
  have hg := RiemannianMetricComplete.pullbackCross G D hc
  rw [hi] at hg
  refine ⟨S.N,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,g,D,?_,hg.fst_of_prod (0 : ℝ),?_,hi⟩
  · rw [parallel_iff] at h ⊢
    intro x
    have hle := curvDerivNorm_le_prod g euclideanMetric 1 x (0 : ℝ)
    rw [← hi,curvatureDerivativeNorm_pullbackMetricCross G D,h] at hle
    exact le_antisymm hle (Real.sqrt_nonneg _)
  · intro x
    apply PIC2.line_restrict
    have hloc : pullbackMetricCross G D = localPullMetric G D D.isLocalDiffeomorph := by
      apply SmoothRiemannianMetric.ext_inner
      intro x v w
      rw [localPullMetric_inner]
      rfl
    rw [← hi,hloc]
    exact PIC2.local_pull D D.isLocalDiffeomorph _ (hp _)

end Paper
end AncientKRF
end
