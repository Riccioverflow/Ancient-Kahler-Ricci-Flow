import KRFRank.Dimension

/-! # The dimension on the covering product is the Ricci rank downstairs -/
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

section
variable [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]
  [SecondCountableTopology M]

theorem AncientFlow.rank_lifted (F : AncientFlow (𝓡 n) M)
    (t : ℝ) (x : UniversalCover M) :
    ricciRank (F.lifted.S.metric t) x = ricciRank (F.S.metric t) (proj x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let a : E →L[ℝ] E := ricciSharp (F.lifted.S.metric t) x
  let b : E →L[ℝ] E := ricciSharp (F.S.metric t) (proj x)
  have he : a = b := by
    apply ContinuousLinearMap.ext
    intro v
    apply inner_ext_at (F.lifted.S.metric t) x
    intro w
    change (F.lifted.S.metric t).inner x (ricciSharp (F.lifted.S.metric t) x v) w =
      (F.S.metric t).inner (proj x) (ricciSharp (F.S.metric t) (proj x) v) w
    rw [inner_ricciSharp,inner_ricciSharp]
    exact ricciTensor_lifted_natural (F.S.metric t) x v w
      (Connection.chartRiemannBasisIdentity_LeviCivita (liftedMetric (F.S.metric t)) x)
      (Connection.chartRiemannBasisIdentity_LeviCivita (F.S.metric t) (proj x))
  exact congrArg (fun L : E →L[ℝ] E => Module.finrank ℝ L.range) he

theorem AncientFlow.KappaSolution.cover_model (h : F.KappaSolution J κ) :
    ∃ (d k : ℕ) (c : ℝ) (B : RicciFactor.{u} d c), n = d + 2*k ∧ Even d ∧ c = κ / 4^k ∧
      (∀ t ≤ 0, ∀ p, ricciRank (F.S.metric t) p = d) ∧
      Product.Models B k F.lifted (coverJ J) := by
  obtain ⟨d,k,c,B,hd,he,hc,hm⟩ := positive_model h.lifted
  rw [finrank_euclideanSpace_fin] at hd
  refine ⟨d,k,c,B,hd,he,hc,?_,hm⟩
  intro t ht p
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have hs : Function.Surjective (proj : UniversalCover M → M) :=
    DifferentialGeometry.Topology.universalCover_proj_surjective_of_pathConnected
  obtain ⟨y,rfl⟩ := hs p
  exact (F.rank_lifted t y).symm.trans (hm.rank h.lifted t ht y)

end

omit [ConnectedSpace M] [SigmaCompactSpace M] in
theorem scalar_zero_of_rank_zero {g : SmoothRiemannianMetric (𝓡 n) M} (x : M)
    (hr : ricciRank g x = 0) : metricScalarAt g x = 0 := by
  have h0 : (ricciSharp g x).toLinearMap = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr)
  apply metricScalarAt_eq_zero_of_ricciTensor_eq_zero
  intro v w
  rw [← inner_ricciSharp,show ricciSharp g x v = 0 from DFunLike.congr_fun h0 v,map_zero]
  rfl

end AncientKRF
end
