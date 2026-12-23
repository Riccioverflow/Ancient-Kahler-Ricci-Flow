import KRFIdentify.LowerDimension
import KRFIdentify.Alternative

/-! # A strict PSH factor of complex dimension at most two is Euclidean -/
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

theorem split_low_exact (hm : m < 6) (hp : P.KappaSolution W κ)
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ Z) (hj : Preserves e W J U)
    (he : ∀ t ≤ 0, pullbackMetricCross (P.S.metric t) e = (a t).prod (b t))
    {Q : SmoothRiemannianMetric (𝓡 m) X} (hQ : ExactForm Q U) :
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
  let T (i : ℕ) := (i:ℝ) + 1
  have ht : ∀ i, 0 < T i := by intro i; unfold T; positivity
  have hu : Tendsto T atTop atTop := tendsto_atTop_mono
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  obtain ⟨d,B,u,hkB,hbB,hc,hsol,hpr,hbd,hnf,_⟩ :=
    nonflat_shrinker hp e he hk hb hi hk' hb' hi' ht' hne p q ht hu
  have hs : Sphere.Shrinker d.P B u :=
    ⟨d.conn,d.complete,hkB,hbB,hsol,hpr,hbd,hnf⟩
  exact (hm.not_ge (d.large_of_exact hs hc (hk' 0 le_rfl) hQ)).elim

/-- The left factor is a κ'-solution and the right factor is simultaneously
standard for every time. Its tangent identification is the one used in descent. -/
theorem split_low_psh (hm : m < 6) (hp : P.KappaSolution W κ)
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ Z) (hj : Preserves e W J U)
    (he : ∀ t ≤ 0, pullbackMetricCross (P.S.metric t) e = (a t).prod (b t))
    {ρ : X → ℝ} (hr : Sphere.StrictPSH (b 0) U ρ) :
    ∃ (F : AncientFlow (𝓡 n) M) (G : AncientFlow (𝓡 m) X),
      F.S.metric = a ∧ G.S.metric = b ∧
      F.KappaSolution J (κ / unitVol m) ∧ G.KappaSolution U (κ / unitVol n) ∧
      (∀ x, ComplexEuclidean G U x) ∧
      ∃ (k : ℕ) (_ : m = 2*k)
        (f : (M × CSpace k) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ,CSpace k),𝓡 j⟯ Z),
        (∀ x v, mfderiv ((𝓡 n).prod 𝓘(ℝ,CSpace k)) (𝓡 j) f x (Cover.modelRotation J k x v) =
          W (f x) (mfderiv ((𝓡 n).prod 𝓘(ℝ,CSpace k)) (𝓡 j) f x v)) ∧
        ∀ t ≤ 0, pullbackMetricCross (P.S.metric t) f =
          (F.S.metric t).prod (euclideanMetric (E := CSpace k)) := by
  obtain ⟨F,G,_,hG,_,_,_,hk,_,_⟩ := inherit_flows hp e hj he
    (Classical.arbitrary M) (Classical.arbitrary X)
  have hk₀ := hk 0 le_rfl
  rw [hG] at hk₀
  obtain ⟨Q,hQ⟩ := Sphere.Dolbeault.of_strict hk₀ hr
  exact split_low_exact hm hp e hj he (Q := Q) hQ

end AncientKRF.Factor
end
