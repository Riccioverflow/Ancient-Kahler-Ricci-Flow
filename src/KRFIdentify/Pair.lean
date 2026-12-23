import KRFIdentify.Anchor
import KRFIdentify.Comparison
import KRFIdentify.Product
import KRFFactor.Result
import KRFFactor.Transport
import DifferentialGeometry.Geometry.Metric.PullbackScaling
import DifferentialGeometry.Geometry.Metric.Product.Completeness

/-! # Isometry of the product limit and the full backward limit -/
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

omit [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] [ConnectedSpace M]
    [NeZero m] [T2Space (TangentBundle (𝓡 m) X)] [ConnectedSpace X]
    [NeZero j] [T2Space (TangentBundle (𝓡 j) Z)] [ConnectedSpace Z] in
theorem dilate_split
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ Z)
    (he : ∀ t ≤ 0, pullbackMetricCross (P.S.metric t) e = (F.S.metric t).prod (G.S.metric t))
    {t : ℝ} (h : 0 < t) :
    pullbackMetricCross ((P.dilate h).metric 0) e =
      ((F.dilate h).metric 0).prod ((G.dilate h).metric 0) := by
  rw [P.dilate_metric,F.dilate_metric,G.dilate_metric,zero_sub,mul_neg_one,
    Metric.Diffeomorph.pullbackMetricCross_scaleMetric,he _ (neg_nonpos.mpr h.le),
    scaleMetric_prod]

omit [ConnectedSpace M] [ConnectedSpace X] [T2Space (TangentBundle (𝓡 n) M)]
    [T2Space (TangentBundle (𝓡 m) X)] in
/-- First take simultaneous limits of the two factors. Further extraction for
the full shrinker does not change either of the factor metrics. -/
theorem identify_pair
    (hp : P.KappaSolution W κ) (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ Z)
    (he : ∀ t ≤ 0, pullbackMetricCross (P.S.metric t) e = (F.S.metric t).prod (G.S.metric t))
    (c : MarkedLimit F o ht) (d : MarkedLimit G q ht) (hs : c.σ = d.σ)
    (hu : Tendsto (T ∘ d.σ) atTop atTop)
    (a : Seed (train hp (fun i => ht (d.σ i)) hu (fun _ => e (o,q))))
    (ha : RiemannianMetricComplete (space a).metric) :
    ∃ Φ : (c.P.M × d.P.M) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ (space a).M,
      Φ (c.P.basepoint,d.P.basepoint) = (space a).basepoint ∧
        pullbackMetricCross (space a).metric Φ = c.P.metric.prod d.P.metric := by
  let : ConnectedSpace c.P.M := c.conn
  let : ConnectedSpace d.P.M := d.conn
  let : ConnectedSpace (space a).M := a.targetConn
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :=
    ⟨by rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
        exact (Nat.add_pos_left (NeZero.pos n) m).ne'⟩
  have hc := charts_of_close c.center c.close
  have hd := charts_of_close d.center d.close
  rw [hs] at hc
  obtain ⟨τ,B,hτ,hB⟩ := anchor_charts hp (e (o,q)) (fun i => ht (d.σ i)) hu a
  have hA := (hc.prod hd).reindex hτ.tendsto_atTop
  exact hA.identify hB (c.complete.prod d.complete) ha e rfl
    (fun i => dilate_split e he (ht (d.σ (τ i))))

end AncientKRF.Factor
end
