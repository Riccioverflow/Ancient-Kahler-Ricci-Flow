import FullKRF.MixedMetricBound

/-! # From smooth spatial convergence to uniform mixed derivative estimates -/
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

variable {n : ℕ}

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Metric.Convergence
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields
open DifferentialGeometry.RicciFlow.Compactness.Fields
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds


/-- Spatial convergence of the smooth extensions suffices for all the
mixed bounds. The larger solution interval provides a left-hand buffer. -/
theorem pointed_mixed_bounds [NeZero n]
    {X : PointedFlowSeq.{u} (𝓡 n)} {P : PointedRiemannianManifold.{u} (𝓡 n)}
    {f : ℕ → ℕ} (Φ : PointedCGHMaps X P f)
    (bf : BumpFamily Φ) (hs : SourceIsSigmaCompact Φ) (ht : TargetIsSigmaCompact Φ)
    (L : SolutionFamily (I := 𝓡 n) (M := P.M))
    (hL : IsSolutionOn L (RealTimeInterval.infiniteClosed 0 0 le_rfl))
    {a R : ℝ} (ha : a < -R) (hR : 0 < R)
    (hslab : Icc a 0 ⊆ X.D.carrier) (hreg : Ioo a 0 ⊆ X.D.regular)
    (hconv : ∀ K : Set P.M, IsCompact K → ∀ r : ℕ, ∀ η : ℝ, 0 < η →
      ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc (-R) 0, metricDerivNormSupOn K r
        (gSeqExt Φ P.metric bf hs i t) (L.metric t) P.metric < η)
    (K : Set P.M) (hK : IsCompact K) (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, MixedMetricBound (gSeqExt Φ P.metric bf hs i) L.metric K R δ p := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let G := gSeqExt Φ P.metric bf hs
  have hG := eventually_gSeqExt_eq_pullback Φ P.metric bf hs
  have hR' := neg_neg_of_pos hR
  obtain ⟨A,hA₀,hA⟩ := exists_pointed_extension_time_jets_on_closed_window
    Φ P.metric bf hs ht ha hR' hslab hreg
  obtain ⟨C,hC₀,hC⟩ := exists_closedWindow_metric_time_fields L hL ha hR'
    (fun _ h => h.2) (fun _ h => h.2)
  have hclose : ∀ᶠ i in atTop, ∀ r q : Fin (p+1), ∀ t ∈ Icc (-R) 0, ∀ z ∈ K,
      tensor02CovDerivNormWith (I := 𝓡 n) r (A i q t - C q t)
        (L.metric t) (L.metric t) z ≤ δ := by
    rw [Filter.eventually_all]
    intro r
    rw [Filter.eventually_all]
    intro q
    apply eventually_atTop.mpr
    exact pointed_error_jets_uniform_on_compact_closedWindow Φ L hL ha hR' hslab hreg
      (fun _ h => h.2) (fun _ h => h.2) G hG A C hA₀ hC₀ hA (fun j s hj x => (hC j s hj x).2)
      isCompact_Icc (Subset.rfl : Icc (-R) 0 ⊆ Icc (-R) 0)
      (fun x i j _ hQ hQt m _ he =>
        DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.chartGram_jets_uniform_of_metric_convergence G L.metric P.metric
          hconv x i j hQ hQt m he) K hK r q δ hδ
  filter_upwards [hclose] with i hi
  refine ⟨fun q t => A i q t - C q t,?_,?_,?_⟩
  · intro t
    exact congrArg₂ (· - ·) (hA₀ i t) (hC₀ t)
  · intro q t h z
    exact (hA i q t h z).sub (hC q t h z).2
  · intro r hr q hq
    exact hi ⟨r,Nat.lt_succ_of_le hr⟩ ⟨q,Nat.lt_succ_of_le hq⟩

end Paper
end AncientKRF
end
