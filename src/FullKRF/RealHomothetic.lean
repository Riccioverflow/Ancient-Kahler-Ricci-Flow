import FullKRF.RealFlowCover
import FullKRF.ShrinkFinite

/-! # A fixed compact symmetric Einstein cover at scale T − t -/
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

omit [SigmaCompactSpace M] in
theorem finite_deck_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {p : X → M} (hc : IsCoveringMap p) (hs : Function.Surjective p) :
    Finite (coveringDeckGroup p) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hk : IsCompact (p ⁻¹' {p x}) := (isClosed_singleton.preimage hc.continuous).isCompact
  have hd : IsDiscrete (p ⁻¹' {p x}) := isDiscrete_iff_discreteTopology.mpr (hc (p x)).1
  let : Finite (p ⁻¹' {p x}) := (hk.finite hd).to_subtype
  let : Finite (FundamentalGroup M (p x)) :=
    DifferentialGeometry.Topology.finite_fundamentalGroup_of_finite_fiber_of_simplyConnected_cover
      p hc (p x) ⟨x,rfl⟩
  let e := DifferentialGeometry.Topology.Covering.IsCoveringMap.deckMulEquivFundamentalGroup
    hc hs (p x)
  exact Finite.of_equiv _ e.symm.toEquiv

theorem RealFlowCover.of_compact_model {k : ℕ} (hd : k = n) (N : RealFactor.{u} k)
    {p : N.total 0 → M} (hp : IsLocalDiffeomorph ((𝓡 k).prod (𝓡 0)) (𝓡 n) ∞ p)
    (hc : IsCoveringMap p) (hs : Function.Surjective p)
    {T : ℝ} (hT : 0 < T)
    (hm : ∀ t ≤ (0:ℝ), ∀ x : N.total 0, ∀ v w : TangentSpace ((𝓡 k).prod (𝓡 0)) x,
      (localPullMetric (F.S.metric t) p hp).inner x v w = (T-t) * (N.bar 0).inner x v w) :
    ∃ P : RealFlowCover F, P.k = n ∧ P.m = 0 := by
  let A : SymmetricFactor.{u} k :=
    { X := N.X, g := scaleMetric T hT N.g, symm := N.symm.scale T hT }
  let : SimplyConnectedSpace (N.total 0) := SimplyConnectedSpace.prod _ _
  let : LocallyPathConnectedSpace N.X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin k)) _
  let : CompactSpace (EuclideanSpace ℝ (Fin 0)) := ⟨Set.Subsingleton.isCompact
    (fun _ _ _ _ => Subsingleton.elim _ _)⟩
  have hf := finite_deck_compact hc hs
  have he : localPullMetric (F.S.metric 0) p hp =
      (scaleMetric T hT N.g).prod (euclideanMetric (E := EuclideanSpace ℝ (Fin 0))) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [hm 0 le_rfl,RealFactor.bar,SmoothRiemannianMetric.prod_inner,
      SmoothRiemannianMetric.prod_inner,scaleMetric_inner,
      show v.2 = 0 from Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _,
      map_zero,zero_apply,add_zero,add_zero,sub_zero]
  have hev (t : ℝ) (ht : t ≤ 0) (x : N.total 0) (v w : TangentSpace ((𝓡 k).prod (𝓡 0)) x) :
      (localPullMetric (F.S.metric t) p hp).inner x v w =
        (scaleMetric T hT N.g).inner x.1 v.1 w.1 -
        2*t * ricciTensor (scaleMetric T hT N.g) x.1 v.1 w.1 +
          (euclideanMetric (E := EuclideanSpace ℝ (Fin 0))).inner x.2 v.2 w.2 := by
    rw [hm t ht,RealFactor.bar,SmoothRiemannianMetric.prod_inner,scaleMetric_inner,
      ricciTensor_scaleMetric,N.einstein,
      show v.2 = 0 from Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _,
      map_zero,zero_apply]
    ring
  exact ⟨⟨⟨k,0,hd,A,p,hp,hs,hc,he⟩,hf,hev⟩,hd,rfl⟩

end Paper
end AncientKRF
end
