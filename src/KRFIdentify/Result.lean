import KRFIdentify.Pair

/-! # The nonflat second factor has a complete nonflat Kähler shrinker limit -/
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
  [T2Space (TangentBundle (𝓡 n) M)] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {T : ℕ → ℝ}
variable {o : M} {ht : ∀ i, 0 < T i}

variable {m : ℕ} [NeZero m]
  {X : Type v} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [IsManifold (𝓡 m) ∞ X] [T2Space X] [SigmaCompactSpace X]
  [T2Space (TangentBundle (𝓡 m) X)] [ConnectedSpace X]
  {G : AncientFlow (𝓡 m) X} {U : TangentJ (𝓡 m) X} {κ : ℝ}
variable {j : ℕ} [NeZero j]
  {Z : Type w} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin j)) Z]
  [IsManifold (𝓡 j) ∞ Z] [T2Space Z] [SigmaCompactSpace Z]
  [T2Space (TangentBundle (𝓡 j) Z)] [ConnectedSpace Z]
  {P : AncientFlow (𝓡 j) Z} {W : TangentJ (𝓡 j) Z} {q : X}

open Identify Backward
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open DifferentialGeometry.Geometry.Metric.RicciSoliton

omit [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] [ConnectedSpace M]
    [NeZero m] [T2Space (TangentBundle (𝓡 m) X)] [ConnectedSpace X]
    [NeZero j] [T2Space (TangentBundle (𝓡 j) Z)] [ConnectedSpace Z] in
theorem not_euclidean
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ Z)
    (he : ∀ t ≤ 0, pullbackMetricCross (P.S.metric t) e = (F.S.metric t).prod (G.S.metric t))
    (hk : F.Kahler J) (hb : F.HasBK J) (hk' : G.Kahler U) (hb' : G.HasBK U)
    {a : ℝ} (ha : a ≤ 0) {z : X} (hz : metricRm04At (G.S.metric a) z ≠ 0)
    (p : M) : ¬ComplexEuclidean P W (e (p,z)) := by
  rintro ⟨k,_,φ,hφ,_,hm⟩
  have hs : metricScalarAt (P.S.metric a) (e (p,z)) = 0 := by
    rw [← hφ,← metricScalar_cross (P.S.metric a) φ,hm a ha]
    exact euclideanMetric_scalarCurvature _
  rw [← metricScalar_cross (P.S.metric a) e,he a ha,metricScalarAt_productMetric] at hs
  have h1 := (pointwise_pinching (hk a ha) p (hb a ha p)).1
  have h2 := (pointwise_pinching (hk' a ha) z (hb' a ha z)).1
  apply hz
  apply (scalar_zero_iff_flat (hk' a ha) z (hb' a ha z)).mp
  change metricScalarAt (F.S.metric a) p + metricScalarAt (G.S.metric a) z = 0 at hs
  linarith

omit [NeZero j] [T2Space (TangentBundle (𝓡 j) Z)] in
/-- The fixed splitting and factor-flow hypotheses are explicit. There is
no independent noncollapsing, limit, soliton, or nonflat-limit hypothesis on X.
The same right comparison maps carry the smooth complex structures and the
curve obstruction. -/
theorem nonflat_shrinker
    (hp : P.KappaSolution W κ) (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ Z)
    (he : ∀ t ≤ 0, pullbackMetricCross (P.S.metric t) e = (F.S.metric t).prod (G.S.metric t))
    (hk : F.Kahler J) (hb : F.HasBK J) (hi : F.IsTypeI)
    (hk' : G.Kahler U) (hb' : G.HasBK U) (hi' : G.IsTypeI)
    {a : ℝ} (ha : a ≤ 0) {z : X} (hz : metricRm04At (G.S.metric a) z ≠ 0)
    (p : M) (q : X) (ht : ∀ i, 0 < T i) (hu : Tendsto T atTop atTop) :
    ∃ (d : MarkedLimit G q ht) (B : TangentJ (𝓡 m) d.P.M) (u : C^∞⟮𝓡 m, d.P.M; ℝ⟯),
      IsKahler d.P.metric B ∧ (∀ x, BKAt d.P.metric B x) ∧
      Parallel.SmoothCharts (d.pulledJ U) B ∧
      gradientRicciSoliton d.P.metric u 1 ∧ (∀ b : ℝ, IsCompact {x | u x ≤ b}) ∧
      (∃ C > (0:ℝ), ∀ x, rmNorm d.P.metric x ≤ C) ∧
      (∃ x, 0 < metricScalarAt d.P.metric x ∧ metricRm04At d.P.metric x ≠ 0) ∧
      ∀ ρ, Sphere.StrictPSH (G.S.metric 0) U ρ →
        ∀ K : Set d.P.M, IsCompact K → ∀ᶠ i in atTop,
          ∀ v : ℂ → d.P.M, Sphere.Holomorphic (d.pulledJ U i) v →
            (∀ z, v z ∈ K) → ∀ x y, v x = v y := by
  obtain ⟨c,d,_,B,hs,hd,_,hkB,_,hbB,_,hconv,hbd,hnf,hcurves⟩ :=
    nonflat_pair hk hb hi hk' hb' hi' (product_noncollapsed hp.nc e he) ha hz p q ht hu
  rcases flat_or_shrinker hp (e (p,q)) (fun i => ht (d.σ i)) hd with hflat |
    ⟨_,_,b,hb0,_,hb1,_,_,f,_,_,_,_,_,_,_,⟨_hf,hsol,_⟩,_,_,_,_,_,hpr,_⟩
  · exact (not_euclidean e he hk hb hk' hb' ha hz p (hflat (e (p,z)))).elim
  have hc := hb0.complete (-1) (by norm_num)
  rw [hb1] at hc
  obtain ⟨Φ,_,hΦ⟩ := identify_pair hp e he c d hs hd b hc
  obtain ⟨u,hu',hsol'⟩ := factor_shrinker hsol Φ hΦ c.P.basepoint
  refine ⟨d,B,u,hkB,hbB,hconv,hsol',?_,hbd,hnf,hcurves⟩
  intro t
  exact factor_sublevel Φ.toHomeomorph c.P.basepoint (f := ⇑f) hu' (hpr t)

end AncientKRF.Factor
end
