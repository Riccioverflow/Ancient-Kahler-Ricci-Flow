import KRFEternal.Transport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceCurvatureDerivativeBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.CurvatureConvergence
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence

/-!
# The full curvature norm under the chosen pullbacks

On each compact time slab the extended metrics converge in C² at a
specified point. Eventually the extensions are genuine pullbacks near
that point, so their curvature norms agree with the original norms.
-/
noncomputable section
open Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open

universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : PointedFlowSeq.{u} (I := I)}
  {P : PointedRiemannianManifold.{u} (I := I)} {σ : ℕ → ℕ}

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

def RmConvergence (Φ : PointedCGHMaps X P σ) (φ : ℕ → ℕ)
    (g : ℝ → SmoothRiemannianMetric I P.M) : Prop :=
  ∀ t ∈ X.D.carrier, ∀ x : P.M,
    Tendsto (fun k => Real.sqrt (normSq0S ((X.term (σ (φ k))).S.metric t) (Φ.map (φ k) x) 4
      (metricRm04At ((X.term (σ (φ k))).S.metric t) (Φ.map (φ k) x))))
      atTop (𝓝 (Real.sqrt (normSq0S (g t) x 4 (metricRm04At (g t) x))))

theorem riemann_converges (Φ : PointedCGHMaps X P σ)
    {R : SmoothRiemannianMetric I P.M} {bf : BumpFamily Φ} {hsrc : SourceIsSigmaCompact Φ}
    {a b t₀ : ℝ} (h0 : t₀ ∈ Ioo a b)
    (hD : X.D = Analysis.TimeInterval.RealTimeInterval.openInterval a b t₀ h0)
    (co : OpenMetricConvergenceData Φ R bf hsrc a b t₀) :
    RmConvergence Φ co.φ co.gInf := by
  intro t ht x
  have hto : t ∈ Ioo a b := by
    simpa only [hD, Analysis.TimeInterval.RealTimeInterval.openInterval] using ht
  obtain ⟨n,hn⟩ := Analysis.TimeInterval.RealTimeInterval.exists_window_nhds h0 hto
  have hw := mem_of_mem_nhds hn
  let G := fun k => gSeqExt Φ R bf hsrc (co.φ k) t
  have cp : MetricCPConvergenceOn {x} 2 G (co.gInf t) R := by
    intro ε hε
    obtain ⟨N,hN⟩ := (OpenMetricConvergenceData.atWindow Φ co n).convergence
      {x} isCompact_singleton 2 ε hε
    exact ⟨N,fun k hk => hN k hk t hw⟩
  have conv := cp.tendsto_normSq_metricRm04At isCompact_singleton (mem_singleton x)
  refine conv.sqrt.congr' ?_
  have he := eventually_curvDerivNorm_gSeqExt_eq Φ R bf hsrc (K := {x}) isCompact_singleton
  filter_upwards [co.strictMono.tendsto_atTop.eventually he] with k hk
  have h := hk t 0 x (mem_singleton x)
  change Real.sqrt (normSq0S (G k) x 4 (metricRm04 (G k) x)) =
    Real.sqrt (normSq0S ((X.term (σ (co.φ k))).S.metric t) (Φ.map (co.φ k) x) 4
      (metricRm04 ((X.term (σ (co.φ k))).S.metric t) (Φ.map (co.φ k) x))) at h
  simpa only [metricRm04_apply] using h


def TensorConvergence (Φ : PointedCGHMaps X P σ) (φ : ℕ → ℕ)
    (g : ℝ → SmoothRiemannianMetric I P.M) : Prop :=
  ∀ t ∈ X.D.carrier, ∀ x : P.M, ∀ a b d e : TangentSpace I x,
    Tendsto (fun k =>
      let D := mfderiv I I (Φ.map (φ k)) x
      (-metricRm04StandardAt ((X.term (σ (φ k))).S.metric t) (Φ.map (φ k) x)
        (D a) (D b) (D d) (D e)))
      atTop (𝓝 (-metricRm04StandardAt (g t) x a b d e))

theorem tensor_converges (Φ : PointedCGHMaps X P σ)
    {R : SmoothRiemannianMetric I P.M} {bf : BumpFamily Φ} {hsrc : SourceIsSigmaCompact Φ}
    {a b t₀ : ℝ} (h0 : t₀ ∈ Ioo a b)
    (hD : X.D = Analysis.TimeInterval.RealTimeInterval.openInterval a b t₀ h0)
    (co : OpenMetricConvergenceData Φ R bf hsrc a b t₀) :
    TensorConvergence Φ co.φ co.gInf := by
  intro t ht x
  have hto : t ∈ Ioo a b := by
    simpa only [hD, Analysis.TimeInterval.RealTimeInterval.openInterval] using ht
  obtain ⟨n,hn⟩ := Analysis.TimeInterval.RealTimeInterval.exists_window_nhds h0 hto
  have hw := mem_of_mem_nhds hn
  let G := fun k => gSeqExt Φ R bf hsrc (co.φ k) t
  have cp : MetricCPConvergenceOn {x} 2 G (co.gInf t) R := by
    intro ε hε
    obtain ⟨N,hN⟩ := (OpenMetricConvergenceData.atWindow Φ co n).convergence
      {x} isCompact_singleton 2 ε hε
    exact ⟨N,fun k hk => hN k hk t hw⟩
  intro v w z u
  have conv := cp.tendsto_metricRm04StandardAt isCompact_singleton (mem_singleton x) v w z u
  refine conv.neg.congr' ?_
  have he := DifferentialGeometry.RicciFlow.Compactness.Fields.eventually_gSeqExt_eq_pullback
    Φ R bf hsrc {x} isCompact_singleton
  filter_upwards [co.strictMono.tendsto_atTop.eventually he] with k hk
  obtain ⟨U,hU,hx,hs,hm⟩ := hk
  exact congrArg Neg.neg (AncientKRF.tensor_local_pullback (G k) ((X.term (σ (co.φ k))).S.metric t)
    (Φ.partialDiffeomorph (co.φ k)) ⟨U,hU⟩ hs (hm t) ⟨x, hx (mem_singleton x)⟩ v w z u)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open
