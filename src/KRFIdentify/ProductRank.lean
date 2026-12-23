import KRFRank.Classification
import DifferentialGeometry.Topology.VanKampen.TwoSidedCollarCover

/-! # Counting the independent positive Ricci directions on a product -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u v w
namespace AncientKRF.Factor
set_option maxHeartbeats 3000000
variable {n : ℕ} [NeZero n]
open scoped Eternal
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {T : ℕ → ℝ}
variable {o : M} {ht : ∀ i, 0 < T i}

variable {m : ℕ} [NeZero m]
  {X : Type v} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [IsManifold (𝓡 m) ∞ X] [T2Space X] [SigmaCompactSpace X]
  [ConnectedSpace X]
  {G : AncientFlow (𝓡 m) X} {U : TangentJ (𝓡 m) X} {κ : ℝ}
variable {j : ℕ}
  {Z : Type w} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin j)) Z]
  [IsManifold (𝓡 j) ∞ Z] [T2Space Z] [SigmaCompactSpace Z]
  [ConnectedSpace Z]
  {P : AncientFlow (𝓡 j) Z} {W : TangentJ (𝓡 j) Z} {q : X}

open Whole
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
variable {a : SmoothRiemannianMetric (𝓡 n) M}
    {b : SmoothRiemannianMetric (𝓡 m) X}


open Backward

open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover
open Product
set_option backward.isDefEq.respectTransparency false
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply


open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar

omit [ConnectedSpace Z] [SigmaCompactSpace Z] in
theorem positive_rank {D : Type*} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    (g : SmoothRiemannianMetric (𝓡 j) Z) (x : Z)
    (L : D →ₗ[ℝ] TangentSpace (𝓡 j) x)
    (h : ∀ v, v ≠ 0 → 0 < ricciTensor g x (L v) (L v)) :
    Module.finrank ℝ D ≤ ricciRank g x := by
  let A := (ricciSharp g x).toLinearMap
  let R := A.rangeRestrict.comp L
  have hi : Function.Injective R := by
    apply (injective_iff_map_eq_zero R).mpr
    intro v hv
    by_contra hn
    have hz : ricciSharp g x (L v) = 0 := congrArg Subtype.val hv
    apply (h v hn).ne'
    rw [← inner_ricciSharp,hz,map_zero,zero_apply]
  exact LinearMap.finrank_le_finrank_of_injective hi

omit [NeZero n] [NeZero m] [T2Space M] [T2Space X] [T2Space Z] [SigmaCompactSpace M]
    [SigmaCompactSpace X] [SigmaCompactSpace Z] [ConnectedSpace M] [ConnectedSpace Z]
    [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 m) ∞ X] [IsManifold (𝓡 j) ∞ Z] in
theorem simply_left [SimplyConnectedSpace Z]
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ Z) : SimplyConnectedSpace M := by
  let q := Classical.arbitrary X
  let i : C(M,Z) := ⟨fun p => e (p,q),
    e.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let r : C(Z,M) := ⟨fun p => (e.symm p).1,continuous_fst.comp e.symm.contMDiff.continuous⟩
  apply simplyConnectedSpace_of_retract i r
  ext x
  exact congrArg Prod.fst (e.symm_apply_apply (x,q))

omit [NeZero n] [NeZero m] [ConnectedSpace M] [ConnectedSpace Z] in
theorem product_rank_bound [SimplyConnectedSpace Z] [CompactSpace M]
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ Z)
    (he : ∀ t ≤ 0, pullbackMetricCross (P.S.metric t) e = (F.S.metric t).prod (G.S.metric t))
    (hk : F.Kahler J) (hb : F.HasBK J)
    {D : Type*} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    {t : ℝ} (ht : t ≤ 0) (p : M) (q : X)
    (L : D →ₗ[ℝ] TangentSpace (𝓡 m) q)
    (h : ∀ v, v ≠ 0 → 0 < ricciTensor (G.S.metric t) q (L v) (L v)) :
    n + Module.finrank ℝ D ≤ ricciRank (P.S.metric t) (e (p,q)) := by
  let : SimplyConnectedSpace M := simply_left e
  have hp := AncientFlow.positive_of_compact_simply_connected hk hb t ht p
  let H := (e.mfderivToContinuousLinearEquiv (by decide) (p,q)).toLinearEquiv.toLinearMap
  let A : EuclideanSpace ℝ (Fin n) × D →ₗ[ℝ] TangentSpace (𝓡 j) (e (p,q)) :=
    H.comp (LinearMap.prodMap LinearMap.id L)
  conv_lhs => rw [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n),← Module.finrank_prod]
  apply positive_rank _ _ A
  rintro ⟨v,w⟩ hn
  have hr := ricciTensor_cross (P.S.metric t) e (p,q) (v,L w) (v,L w)
  rw [he t ht,ricciTensor_productMetric] at hr
  refine lt_of_lt_of_eq ?_ hr
  change 0 < ricciTensor (F.S.metric t) p v v + ricciTensor (G.S.metric t) q (L w) (L w)
  by_cases hv : v = 0
  · have hw : w ≠ 0 := fun hw => hn (Prod.ext hv hw)
    rw [hv,map_zero,zero_add]
    exact h w hw
  by_cases hw : w = 0
  · rw [hw,map_zero,map_zero,add_zero]
    exact hp _ hv
  exact add_pos (hp _ hv) (h _ hw)

end AncientKRF.Factor
end
