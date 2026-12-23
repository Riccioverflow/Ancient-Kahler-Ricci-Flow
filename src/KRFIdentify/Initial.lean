import KRFFactor.FixedProduct
import KRFIdentify.LowDescent
import KRFIdentify.Alternative

/-! # A time-zero splitting on the universal cover suffices for the factor alternative -/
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
universe u v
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
  {Z : Type u} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin j)) Z]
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

variable [LocallyPathConnectedSpace Z] [SemilocallySimplyConnectedSpace Z] [Inhabited Z]
  [SecondCountableTopology Z] [CompactSpace M]


theorem descend_initial (hp : P.KappaSolution W κ)
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ UniversalCover Z) (hj : Preserves e (coverJ W) J U)
    (he : pullbackMetricCross (P.lifted.S.metric 0) e = a.prod b)
    {ρ : X → ℝ} (hr : Sphere.StrictPSH b U ρ) :
    (SimplyConnectedSpace Z ∧ (∀ t ≤ 0, ∀ x, ricciRank (P.S.metric t) x = n) ∧
      ∃ (k : ℕ) (C : RicciFactor.{u} n (κ / unitVol m)), m = 2*k ∧
        CompactSpace C.N ∧ Product.Models C k P W) ∨
    (6 ≤ m ∧ ∃ (Q : PointedRiemannianManifold.{v} (𝓡 m)) (B : TangentJ (𝓡 m) Q.M)
      (u : C^∞⟮𝓡 m, Q.M; ℝ⟯) (V : ℕ → TangentJ (𝓡 m) Q.M),
      Sphere.Shrinker Q B u ∧ Sphere.SphereFreeApproximation Q B V) := by
  obtain ⟨a',b',_,hb,hs⟩ := fixed_product e he hj hp.lifted.kahler hp.lifted.bk
  subst b
  by_cases hm : m < 6
  · exact Or.inl (descend_low_psh hm hp e hj hs hr)
  rcases split_alternative hp.lifted e hj hs hr with hd | h
  · obtain ⟨F,G,_,_,hF,_,_,k,hk,f,hf,hg⟩ := hd
    let : SimplyConnectedSpace M := hF.simply_of_compact
    let C : RicciFactor.{u} n (κ / unitVol m) := ⟨M,F,J,hF,hF.compact_ricci_positive⟩
    let : CompactSpace C.N := inferInstanceAs (CompactSpace M)
    have hc : Product.Models C k P.lifted (coverJ W) := ⟨f,hf,hg⟩
    obtain ⟨hs',hd'⟩ := hp.descend_compact_factor C hc
    exact Or.inl ⟨hs',hd'.rank hp,k,C,hk,by infer_instance,hd'⟩
  · exact Or.inr ⟨le_of_not_gt hm,h⟩

theorem descend_low_initial (hm : m < 6) (hp : P.KappaSolution W κ)
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ UniversalCover Z) (hj : Preserves e (coverJ W) J U)
    (he : pullbackMetricCross (P.lifted.S.metric 0) e = a.prod b)
    {ρ : X → ℝ} (hr : Sphere.StrictPSH b U ρ) :
    SimplyConnectedSpace Z ∧ (∀ t ≤ 0, ∀ x, ricciRank (P.S.metric t) x = n) ∧
      ∃ (k : ℕ) (C : RicciFactor.{u} n (κ / unitVol m)), m = 2*k ∧
        CompactSpace C.N ∧ Product.Models C k P W :=
  (descend_initial hp e hj he hr).resolve_right (fun h => hm.not_ge h.1)

theorem theorem_3_3_of_small_initial (hn : n < 4) (hm : m < 6) (hp : P.KappaSolution W κ)
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ UniversalCover Z) (hj : Preserves e (coverJ W) J U)
    (he : pullbackMetricCross (P.lifted.S.metric 0) e = a.prod b)
    {ρ : X → ℝ} (hr : Sphere.StrictPSH b U ρ) : Classification P W := by
  obtain ⟨_,h,_⟩ := descend_low_initial hm hp e hj he hr
  exact hp.theorem_3_3_of_rank_lt_four (p := Classical.arbitrary Z) (t := 0) le_rfl
    ((h _ le_rfl _).trans_lt hn)

end AncientKRF.Factor
end
