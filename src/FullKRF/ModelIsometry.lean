import FullKRF.ModelPresentation
import DifferentialGeometry.Geometry.Metric.Pullback.Product

/-! # Standard coordinates for zero- and one-dimensional Euclidean factors -/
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
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem linear_pull_euclidean {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] (e : E ≃ₗᵢ[ℝ] D) :
    pullbackMetricCross (euclideanMetric (E := D))
      e.toContinuousLinearEquiv.toDiffeomorph = euclideanMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [pullbackMetricCross_inner,euclideanMetric_inner,euclideanMetric_inner]
  change inner ℝ
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) (e : E → D) x v)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) (e : E → D) x w) = inner ℝ v w
  rw [mfderiv_eq_fderiv]
  change inner ℝ
      ((fderiv ℝ e.toContinuousLinearEquiv.toContinuousLinearMap x) v)
      ((fderiv ℝ e.toContinuousLinearEquiv.toContinuousLinearMap x) w) = inner ℝ v w
  rw [ContinuousLinearMap.fderiv]
  exact e.inner_map_map v w

open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
universe w
omit [SigmaCompactSpace M]

omit [T2Space M] in
theorem compact_coords (N : RealFactor.{w} n) (e : N.X ≃ₘ⟮𝓡 n,𝓡 n⟯ M)
    (he : pullbackMetricCross G e = N.g) :
    ∃ d : N.total 0 ≃ₘ⟮(𝓡 n).prod (𝓡 0),𝓡 n⟯ M,
      pullbackMetricCross G d = N.bar 0 := by
  let p : N.total 0 ≃ₘ⟮(𝓡 n).prod (𝓡 0),𝓡 n⟯ N.X :=
    { toFun := Prod.fst
      invFun := fun v => (v,0)
      left_inv := fun y => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_fst
      contMDiff_invFun := contMDiff_id.prodMk contMDiff_const }
  refine ⟨p.trans e,?_⟩
  rw [← pullbackMetricCross_trans,he]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [RealFactor.bar,SmoothRiemannianMetric.prod_inner,
    show v.2 = 0 from Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _,
    map_zero,zero_apply,add_zero]
  change N.g.inner x.1
      (mfderiv ((𝓡 n).prod (𝓡 0)) (𝓡 n) Prod.fst x v)
      (mfderiv ((𝓡 n).prod (𝓡 0)) (𝓡 n) Prod.fst x w) = _
  rw [mfderiv_fst]
  rfl

theorem line_coords (N : RealFactor.{w} n) (e : N.X ≃ₘ⟮𝓡 n,𝓡 n⟯ M)
    (he : pullbackMetricCross G e = N.g) :
    ∃ d : N.total 1 ≃ₘ⟮(𝓡 n).prod (𝓡 1),(𝓡 n).prod 𝓘(ℝ,ℝ)⟯ M × ℝ,
      pullbackMetricCross (G.prod euclideanMetric) d = N.bar 1 := by
  let L : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  refine ⟨e.prodCongrCross L.toContinuousLinearEquiv.toDiffeomorph,?_⟩
  rw [Metric.Pullback.Diffeomorph.pullbackMetricCross_prodCongrCross,
    linear_pull_euclidean,he]

end Paper
end AncientKRF
end
