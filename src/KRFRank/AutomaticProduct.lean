import KRFRank.RotationSplit
import KRFRank.ProductBounds

/-! # Positive Ricci curvature forces every isometric product to respect the complex structure -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {l m : ℕ} {N X : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin l)) N]
  [IsManifold (𝓡 l) ∞ N] [T2Space N] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X] [T2Space X]
  {g : SmoothRiemannianMetric (𝓡 l) N} {k : SmoothRiemannianMetric (𝓡 m) X}
  {κ δ : ℝ}

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {a : ℝ}
local notation "Iₚ" => ModelWithCorners.prod (𝓡 l) (𝓡 m)

open DifferentialGeometry.Geometry.Metric.TensorInner
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
variable {J : TangentJ (𝓡 n) M} {U : TangentJ ((𝓡 l).prod (𝓡 m)) (N × X)}

theorem Factor.rotation_commutes
    (hu : IsKahler (g.prod k) U)
    (hp : ∀ x v, v ≠ 0 → 0 < ricciTensor (g.prod k) x v v)
    (z : N × X) (v : TangentSpace Iₚ z) :
    U z (v.1,0) = ((U z v).1,0) := by
  let P (u : TangentSpace Iₚ z) : TangentSpace Iₚ z := (u.1,0)
  let R := riemannOp (leviCivitaConnection (g.prod k)) z
  have he (u w y : TangentSpace Iₚ z) : R u w (P y) = R (P u) (P w) y := by
    unfold R P
    rw [riemannOp_productMetric,riemannOp_productMetric]
    simp
  let a : TangentSpace Iₚ z := U z (P v) - P (U z v)
  have hh (u w : TangentSpace Iₚ z) : R u w a = 0 := by
    unfold a
    rw [map_sub,he u w (U z v)]
    unfold R
    rw [hu.commute,hu.commute,show riemannOp (leviCivitaConnection (g.prod k)) z u w (P v) =
      riemannOp (leviCivitaConnection (g.prod k)) z (P u) (P w) v from he u w v,sub_self]
  apply sub_eq_zero.mp
  change a = 0
  by_contra ha
  have hr := hp z a ha
  obtain ⟨e,he'⟩ := Tensor0S.Coordinates.exists_orthonormal_basis (g.prod k) z
  rw [ricciTensor_eq_orthonormal_trace _ _ a a e he'] at hr
  unfold R at hh
  simp only [hh,map_zero,zero_apply,Finset.sum_const_zero,lt_self_iff_false] at hr

theorem Factor.holomorphic_of_positive [ConnectedSpace N] [ConnectedSpace X]
    (e : (N × X) ≃ₘ⟮Iₚ,𝓡 n⟯ M) (he : pullbackMetricCross G e = g.prod k)
    (hk : IsKahler G J) (hp : ∀ x v, v ≠ 0 → 0 < ricciTensor G x v v) :
    ∃ (A : TangentJ (𝓡 l) N) (B : TangentJ (𝓡 m) X), Preserves e J A B := by
  have hu := Descent.kahler_cross e hk
  rw [he] at hu
  have hpos : ∀ z v, v ≠ 0 → 0 < ricciTensor (g.prod k) z v v := by
    intro z v hv
    have hne : mfderiv Iₚ (𝓡 n) e z v ≠ 0 :=
      fun hh => hv ((e.mfderivToContinuousLinearEquiv (by simp) z).injective
        (hh.trans (map_zero (mfderiv Iₚ (𝓡 n) e z)).symm))
    have h := hp _ _ hne
    rw [← ricciTensor_cross,he] at h
    exact h
  obtain ⟨A,B,hAB⟩ := split_rotation hu (rotation_commutes hu hpos)
    (Classical.arbitrary N) (Classical.arbitrary X)
  refine ⟨A,B,fun z v => ?_⟩
  rw [← hAB]
  exact Descent.cross_apply e J z v

end AncientKRF
end
