import KRFIdentify.ExactLimit
import KRFIdentify.Alternative

/-! # The Euclidean right factor from exactness at arbitrarily remote scales -/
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
variable {a : ℝ → SmoothRiemannianMetric (𝓡 n) M}
    {b : ℝ → SmoothRiemannianMetric (𝓡 m) X}


open Backward

/-- Only the total product is assumed to be κ-noncollapsed. The comparison
metrics on X need not equal its flow metrics, or be fixed in time. -/
theorem split_comparable_exact (hp : P.KappaSolution W κ)
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ Z) (hj : Preserves e W J U)
    (he : ∀ t ≤ 0, pullbackMetricCross (P.S.metric t) e = (a t).prod (b t))
    {D : ℝ} (hd : 0 < D)
    (hf : ∃ᶠ T : ℝ in atTop, ∃ q, ExactForm q U ∧ DistortionBound (b (-T)) q D) :
    (∃ (F : AncientFlow (𝓡 n) M) (G : AncientFlow (𝓡 m) X),
      F.S.metric = a ∧ G.S.metric = b ∧
      F.KappaSolution J (κ / unitVol m) ∧ G.KappaSolution U (κ / unitVol n) ∧
      (∀ x, ComplexEuclidean G U x) ∧
      ∃ (k : ℕ) (_ : m = 2*k)
        (f : (M × CSpace k) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ,CSpace k),𝓡 j⟯ Z),
        (∀ x v, mfderiv ((𝓡 n).prod 𝓘(ℝ,CSpace k)) (𝓡 j) f x (Cover.modelRotation J k x v) =
          W (f x) (mfderiv ((𝓡 n).prod 𝓘(ℝ,CSpace k)) (𝓡 j) f x v)) ∧
        ∀ t ≤ 0, pullbackMetricCross (P.S.metric t) f =
          (F.S.metric t).prod (euclideanMetric (E := CSpace k))) := by
  let p := Classical.arbitrary M
  let q := Classical.arbitrary X
  obtain ⟨F,G,hF,hG,hk,hb,hi,hk',hb',hi'⟩ := inherit_flows hp e hj he p q
  subst a
  subst b
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  let : T2Space (TangentBundle (𝓡 m) X) := inferInstance
  by_cases hz : ∀ t ≤ 0, ∀ x, metricScalarAt (G.S.metric t) x = 0
  · obtain ⟨hF',hG',hE⟩ := flat_factors hk hb hi hk' hb' hi'
      (product_noncollapsed hp.nc e he) hz
    exact ⟨F,G,rfl,rfl,hF',hG',hE,replace_flat e hj he (hE q)⟩
  push Not at hz
  obtain ⟨t,ht',x,hx⟩ := hz
  have hne : metricRm04At (G.S.metric t) x ≠ 0 :=
    fun h0 => hx (metricScalarAt_eq_zero_of_metricRm04At_eq_zero _ _ h0)
  choose T hT hl using fun i : ℕ => frequently_atTop.mp hf ((i:ℝ)+1)
  have ht (i) : 0 < T i := lt_of_lt_of_le (by positivity) (hT i)
  have hu : Tendsto T atTop atTop := tendsto_atTop_mono
    (fun i => (le_add_of_nonneg_right zero_le_one).trans (hT i)) tendsto_natCast_atTop_atTop
  obtain ⟨d,B,u,hkB,hbB,hc,hsol,hpr,hbd,hnf,_⟩ :=
    nonflat_shrinker hp e he hk hb hi hk' hb' hi' ht' hne p q ht hu
  have hs : Sphere.Shrinker d.P B u :=
    ⟨d.conn,d.complete,hkB,hbB,hsol,hpr,hbd,hnf⟩
  exact (d.excludes_shrinker hs hc hd hl).elim

theorem split_exact (hp : P.KappaSolution W κ)
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ Z) (hj : Preserves e W J U)
    (he : ∀ t ≤ 0, pullbackMetricCross (P.S.metric t) e = (a t).prod (b t))
    (hf : ∃ᶠ T : ℝ in atTop, ExactForm (b (-T)) U) :
    (∃ (F : AncientFlow (𝓡 n) M) (G : AncientFlow (𝓡 m) X),
      F.S.metric = a ∧ G.S.metric = b ∧
      F.KappaSolution J (κ / unitVol m) ∧ G.KappaSolution U (κ / unitVol n) ∧
      (∀ x, ComplexEuclidean G U x) ∧
      ∃ (k : ℕ) (_ : m = 2*k)
        (f : (M × CSpace k) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ,CSpace k),𝓡 j⟯ Z),
        (∀ x v, mfderiv ((𝓡 n).prod 𝓘(ℝ,CSpace k)) (𝓡 j) f x (Cover.modelRotation J k x v) =
          W (f x) (mfderiv ((𝓡 n).prod 𝓘(ℝ,CSpace k)) (𝓡 j) f x v)) ∧
        ∀ t ≤ 0, pullbackMetricCross (P.S.metric t) f =
          (F.S.metric t).prod (euclideanMetric (E := CSpace k))) := by
  apply split_comparable_exact hp e hj he zero_lt_one
  refine hf.mono fun T hT => ⟨_,hT,fun x => ⟨1,zero_lt_one,fun v => ?_⟩⟩
  simp

end AncientKRF.Factor
end
