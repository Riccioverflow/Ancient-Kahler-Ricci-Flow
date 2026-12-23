import FullKRF.RealCoverSpace
import FullKRF.RealLift
import FullKRF.RealHermitian

/-! # Descent of the full classification from the universal cover -/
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
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open Factor DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Topology.Covering DifferentialGeometry.Topology.Covering.UniversalCover
variable [ConnectedSpace M] [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M]
  [Inhabited M] [SecondCountableTopology M]

omit [ConnectedSpace M] [SigmaCompactSpace M] [SecondCountableTopology M] in
theorem descent_pull {k m : ℕ} {N : SymmetricFactor.{u} k}
    (e : (N.X × EuclideanSpace ℝ (Fin m)) ≃ₘ⟮(𝓡 k).prod (𝓡 m),𝓡 n⟯ UniversalCover M)
    (hd : IsLocalDiffeomorph ((𝓡 k).prod (𝓡 m)) (𝓡 n) ∞ (proj ∘ e)) :
    localPullMetric G (proj ∘ e) hd = pullbackMetricCross (liftedMetric G) e := by
  rw [universalCover_liftedMetric_eq_localPull]
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  rw [localPullMetric_inner,pullbackMetricCross_inner,localPullMetric_inner]
  have h := mfderiv_comp z ((proj_contMDiff (I := 𝓡 n)).mdifferentiableAt (by simp) (x := e z))
      (e.contMDiff.mdifferentiableAt (by simp))
  rw [h]
  rfl

/-- Final descent in the proof of Theorem 1.2. The entire time-dependent
covering metric and the factor dimensions survive. The group order is
bounded independently of the Type-I constant. -/
theorem RealFlowCover.descend (P : RealFlowCover F.lifted) (h : RealKappa F κ)
    (hi : F.IsTypeI) :
    ∃ Q : RealFlowCover F, Q.k = P.k ∧ Q.m = P.m ∧
      (Nat.card (coveringDeckGroup Q.projection) : ℝ) ≤ commonBound n κ := by
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨e,_,hev⟩ := P.trivial_cover
  let D := P.N.X × EuclideanSpace ℝ (Fin P.m)
  let p : D → M := proj ∘ e
  have hc : IsCoveringMap p := proj_isCoveringMap.comp_homeomorph e.toHomeomorph
  have hu : Function.Surjective p :=
    DifferentialGeometry.Topology.universalCover_proj_surjective_of_pathConnected.comp e.surjective
  let I := (𝓡 P.k).prod (𝓡 P.m)
  have hd : IsLocalDiffeomorph I (𝓡 n) ∞ p :=
    isLocalDiffeomorph_comp (proj_localDiffeo (I := 𝓡 n)) e.isLocalDiffeomorph
  have hm (t : ℝ) : localPullMetric (F.S.metric t) p hd =
      pullbackMetricCross (F.lifted.S.metric t) e := by
    exact descent_pull (N := P.N) (G := F.S.metric t) e hd
  have h0 : localPullMetric (F.S.metric 0) p hd =
      P.N.g.prod (euclideanMetric (E := EuclideanSpace ℝ (Fin P.m))) := by
    rw [hm]
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [hev 0 le_rfl,SmoothRiemannianMetric.prod_inner,mul_zero,zero_mul,sub_zero]
  let C : SymmetricCover (F.S.metric 0) := ⟨P.k,P.m,P.dim,P.N,p,hd,hu,hc,h0⟩
  obtain ⟨hf,hb⟩ := C.deck_order h hi
  refine ⟨⟨C,hf,?_⟩,rfl,rfl,hb⟩
  intro t ht x v w
  exact (congrArg (fun G : SmoothRiemannianMetric I D => G.inner x v w) (hm t)).trans
    (hev t ht x v w)

/-- The Kähler structure need not be invariant under the deck group. -/
theorem theorem_1_2_kahler_lift (h : RealKappa F κ)
    {A : TangentJ (𝓡 n) (UniversalCover M)} (hj : F.lifted.Kahler A) :
    ∃ P : RealFlowCover F, (Nat.card (coveringDeckGroup P.projection) : ℝ) ≤ commonBound n κ := by
  obtain ⟨P,_⟩ := theorem_1_2_kahler h.lifted hj
  obtain ⟨Q,_,_,hb⟩ := P.descend h (h.typeI_of_kahler_lift hj)
  exact ⟨Q,hb⟩

theorem theorem_2_10_kahler_lift [CompactSpace M] (h : RealKappa F κ)
    {A : TangentJ (𝓡 n) (UniversalCover M)} (hj : F.lifted.Kahler A) :
    ∃ P : RealFlowCover F, P.k = n ∧ P.m = 0 := by
  obtain ⟨P,_⟩ := theorem_1_2_kahler_lift h hj
  have hz := P.compact_iff.mp inferInstance
  have hd := P.dim
  exact ⟨P,by omega,hz⟩

end Paper
end AncientKRF
end
