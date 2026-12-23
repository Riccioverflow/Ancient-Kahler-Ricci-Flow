import KRFRank.RankCompact
import DifferentialGeometry.Geometry.Curvature.Product

/-! # Transfer of curvature operator nonnegativity along the holomorphic product model -/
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


open TwoPlanes Backward


omit [ConnectedSpace M] in
theorem Product.Models.operator_of_factor {k d : ℕ} {B : RicciFactor.{u} d κ}
    (h : Product.Models B k F J) {t : ℝ} (ht : t ≤ 0)
    (hop : ∀ x, metricAlgebraicCurvatureTensorAt (B.flow.S.metric t) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := 𝓡 d)) (p : M) :
    metricAlgebraicCurvatureTensorAt (F.S.metric t) p ∈
      algebraicCurvatureOperatorNonnegativeCone (I := 𝓡 n) := by
  obtain ⟨e,_,he⟩ := h
  obtain ⟨x,rfl⟩ := e.surjective p
  let D : (EuclideanSpace ℝ (Fin d) × CSpace k) ≃ₗ[ℝ] TangentSpace (𝓡 n) (e x) :=
    (e.mfderivToContinuousLinearEquiv (by decide) x).toLinearEquiv
  let A : TangentSpace (𝓡 n) (e x) → TangentSpace (𝓡 d) x.1 := fun v => (D.symm v).1
  have hval (u v y z : TangentSpace (𝓡 n) (e x)) :
      metricRm04StandardAt (F.S.metric t) (e x) u v y z =
        metricRm04StandardAt (B.flow.S.metric t) x.1 (A u) (A v) (A y) (A z) := by
    have H := metricRm04Standard_pullbackCross (F.S.metric t) e x
      (D.symm u) (D.symm v) (D.symm y) (D.symm z)
    change _ = metricRm04StandardAt (F.S.metric t) (e x) (D (D.symm u)) (D (D.symm v))
      (D (D.symm y)) (D (D.symm z)) at H
    simp only [D.apply_symm_apply,he _ ht] at H
    rw [← H,metricRm04StandardAt_apply,metricRm04At_productMetric_apply,
      euclideanMetric_metricRm04At_eq_zero,zero_apply,add_zero,
      metricRm04StandardAt_apply]
    apply congrArg
    funext i
    fin_cases i <;> rfl
  rw [metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff]
  intro m a v w
  refine le_of_le_of_eq ((metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
    _ _).mp (hop x.1) m a (fun i => A (v i)) (fun i => A (w i))) ?_
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun r => a i * a j * r) (hval (v i) (w i) (w j) (v j)).symm

end AncientKRF
end
