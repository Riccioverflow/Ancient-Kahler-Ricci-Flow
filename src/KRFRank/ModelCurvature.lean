import KRFRank.ParallelPositive
import KRFRank.RankCompact
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
import DifferentialGeometry.Geometry.Curvature.UniversalCover
import DifferentialGeometry.Geometry.Curvature.Product

/-! # Parallel curvature on a flat product and its first factor -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply


open Symmetry
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Operator


theorem Symmetry.norm_iff {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    (g : SmoothRiemannianMetric I X) (x : X) :
    curvDerivNorm 1 g x = 0 ↔ curvCovDeriv g 1 x = 0 := by
  unfold curvDerivNorm curvDerivNormSq
  rw [Real.sqrt_eq_zero (FiberMetric.normSq0S_nonneg _ _ _ _),FiberMetric.normSq0S_eq_zero_iff]

omit [SigmaCompactSpace M] [ConnectedSpace M] in
theorem Symmetry.parallel_iff (g : SmoothRiemannianMetric (𝓡 n) M) :
    ParallelCurvature g ↔ ∀ p, curvDerivNorm 1 g p = 0 := by
  simp only [norm_iff]
  rfl

theorem Symmetry.euclidean_derivative {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x : E) :
    curvDerivNorm 1 euclideanMetric x = 0 := by
  rw [norm_iff]
  have he : curvCovDeriv (euclideanMetric (E := E)) 0 = 0 := by
    refine DFunLike.ext _ _ fun y => ?_
    apply TensorField.tensor0SSpace_ext
    intro w
    change metricRm04At euclideanMetric y w = 0
    rw [euclideanMetric_metricRm04At_eq_zero]
    rfl
  rw [curvCovDeriv_succ,he,curvStep_eq_covStep,covStep_zero]
  rfl

omit [ConnectedSpace M] in
theorem ComplexEuclidean.parallel {p : M} (h : ComplexEuclidean F J p)
    {t : ℝ} (ht : t ≤ 0) : ParallelCurvature (F.S.metric t) := by
  obtain ⟨m,_,e,_,_,he⟩ := h
  rw [parallel_iff]
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  refine (curvatureDerivativeNorm_pullbackMetricCross (F.S.metric t) e 1 y).symm.trans ?_
  rw [he _ ht,euclidean_derivative]

omit [ConnectedSpace M] in
theorem Product.Models.parallel_iff_factor {k d : ℕ} {B : RicciFactor.{u} d κ}
    (h : Product.Models B k F J) {t : ℝ} (ht : t ≤ 0) :
    ParallelCurvature (F.S.metric t) ↔ ParallelCurvature (B.flow.S.metric t) := by
  obtain ⟨e,_,he⟩ := h
  have transfer (x : B.N) (y : CSpace k) :
      curvDerivNorm 1 ((B.flow.S.metric t).prod (euclideanMetric (E := CSpace k))) (x,y) =
        curvDerivNorm 1 (F.S.metric t) (e (x,y)) := by
    rw [← he _ ht,curvatureDerivativeNorm_pullbackMetricCross]
  rw [parallel_iff,parallel_iff]
  constructor
  · intro hp x
    have hle := curvDerivNorm_le_prod (B.flow.S.metric t) euclideanMetric 1 x (0 : CSpace k)
    rw [transfer,hp] at hle
    exact le_antisymm hle (Real.sqrt_nonneg _)
  intro hp z
  obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
  refine (transfer x y).symm.trans ?_
  rw [norm_iff]
  apply ContinuousMultilinearMap.ext
  intro w
  have hflat (z : CSpace k) (v : Fin 4 → TangentSpace 𝓘(ℝ,CSpace k) z) :
      metricRm04At euclideanMetric z v = 0 := by rw [euclideanMetric_metricRm04At_eq_zero]; rfl
  rw [curvCovDeriv_prod_fst _ _ hflat,(norm_iff _ _).mp (hp x)]
  rfl

theorem Classification.parallel (h : Classification F J) {t : ℝ} (ht : t ≤ 0) :
    ParallelCurvature (F.S.metric t) := by
  rcases h with hf | ⟨_,_,_,_,_,_,_,hs,hm⟩
  · exact (hf (Classical.arbitrary M)).parallel ht
  exact (hm.parallel_iff_factor ht).mpr (nabla_zero hs t ht)

end AncientKRF
end
