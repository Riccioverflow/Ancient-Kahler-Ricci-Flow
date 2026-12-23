import KRFRank.OrthogonalNull
import KRFRank.PlaneOperator

/-! # Pointwise curvature of all noncompact ancient κ-solutions on complex surfaces -/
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



variable {g : SmoothRiemannianMetric (𝓡 n) M} {x : M}

open TwoPlanes Sphere.Ray

/-- In complex dimension two the curvature tensor of every noncompact
κ-solution is a sum of the tensors of two orthogonal complex lines. -/
theorem AncientFlow.KappaSolution.pointwise_product_four (hs : F.KappaSolution J κ)
    (hn : ¬ CompactSpace M) (hd : n = 4) {t : ℝ} (ht : t ≤ 0) (p : M) :
    ∃ e, ProductAt (F.S.metric t) J p e := by
  have hk := hs.kahler t ht
  have hb := hs.bk t ht p
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
  by_cases hp : ∀ x, ComplexEuclidean F J x
  · obtain ⟨u,v,hu,hv,ho,ho',hz⟩ := hs.orthogonal_null_four hn hd ht p
    have hr := Backward.rank_zero_of_euclidean (hp p) ht
    have h₀ : (ricciSharp (F.S.metric t) p).toLinearMap = 0 :=
      LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr)
    have hr' : ricciTensor (F.S.metric t) p u u = 0 := by
      rw [← inner_ricciSharp,show ricciSharp (F.S.metric t) p u = 0 from
        DFunLike.congr_fun h₀ u,map_zero]
      rfl
    have hh := (hk.ricci_null_iff p hb u).mp hr'
    exact product_of_null_pair hk hb hm hu hv ho ho' ⟨hz,hh _ _ _,hh _ _ _⟩
  obtain ⟨u,v,hu,hv,ho,ho',hz,_⟩ := Backward.real_null_ray_at_of_noncompact_four hs hn hd hp ht p
  obtain ⟨e,he,_⟩ := product_of_null hk hb hm hu hv ho ho' hz
  exact ⟨e,he⟩

theorem AncientFlow.KappaSolution.operator_nonnegative_four (hs : F.KappaSolution J κ)
    (hn : ¬ CompactSpace M) (hd : n = 4) {t : ℝ} (ht : t ≤ 0) (p : M) :
    metricAlgebraicCurvatureTensorAt (F.S.metric t) p ∈
      algebraicCurvatureOperatorNonnegativeCone (I := 𝓡 n) := by
  obtain ⟨e,he⟩ := hs.pointwise_product_four hn hd ht p
  exact he.operator_nonneg (hs.kahler _ ht) (hs.bk _ ht _)

theorem AncientFlow.KappaSolution.sectional_nonnegative_four (hs : F.KappaSolution J κ)
    (hn : ¬ CompactSpace M) (hd : n = 4) {t : ℝ} (ht : t ≤ 0) (p : M)
    (u v : TangentSpace (𝓡 n) p) :
    0 ≤ paperRm (F.S.metric t) p u v u v := by
  obtain ⟨e,he⟩ := hs.pointwise_product_four hn hd ht p
  exact he.sectional_nonneg (hs.kahler _ ht) (hs.bk _ ht _) u v

end AncientKRF
end
