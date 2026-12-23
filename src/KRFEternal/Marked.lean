/-
Adapted from DifferentialGeometry v1.0.0, Geometry/Flow/RicciFlow/Compactness/
Fields/Open/Existence.lean, Fields/Open/FlowLimit.lean
Copyright 2026 The DifferentialGeometry contributors. Apache-2.0.
Modified for AncientKRF to retain the initial metric, the comparison maps
and the exact extraction, or to separate the time-zero construction.
See DifferentialGeometry-LICENSE and DifferentialGeometry-NOTICE.
-/
import KRFEternal.Models
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.Hamilton

import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.Completeness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.FlowLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.InitialMetric
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceEstimates
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.FlowOfMetric



open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false
set_option maxHeartbeats 380000

noncomputable section

open Set Function Filter Bundle Manifold DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : Foundations.PointedFlowSeq (I := I)}



/-- The C^p error uses the actual limit family on the original domains.
It is measured using the restriction of the fixed time-zero metric. -/
def chartError {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
    {σ : ℕ → ℕ} (Φ : Foundations.PointedCGHMaps (I := I) X P σ)
    (k : ℕ)
    (g : letI : TopologicalSpace P.M := P.topology
         letI : ChartedSpace H P.M := P.charted
         letI : IsManifold I ∞ P.M := P.smooth
         ℝ → SmoothRiemannianMetric I P.M)
    (K : Set P.M) (p : ℕ) (t : ℝ) : ℝ :=
  letI : TopologicalSpace P.M := P.topology
  letI : ChartedSpace H P.M := P.charted
  letI : IsManifold I ∞ P.M := P.smooth
  letI : SigmaCompactSpace P.M := P.sigmaCompact
  letI : T2Space P.M := P.t2
  let hsrc := DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I
    (Foundations.PointedCGHMaps.source_open (I := I) Φ k)
  (Foundations.SourceDomainMetricData.ofRestrictPullback (I := I) (Φ := Φ) (k := k)
      hsrc (fun _ => sourceMetricRestriction (I := I) Φ P.metric k) g).derivNormSupOn K p t

/-- The extracted metric lives on the specified time-zero manifold.
Both convergence statements use exactly the same indices. -/
def Marked (X : Foundations.PointedFlowSeq (I := I))
    (P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I))
    (σ : ℕ → ℕ) (Φ : Foundations.PointedCGHMaps (I := I) X P σ) : Prop :=
  letI : TopologicalSpace P.M := P.topology
  letI : ChartedSpace H P.M := P.charted
  letI : IsManifold I ∞ P.M := P.smooth
  letI : SigmaCompactSpace P.M := P.sigmaCompact
  letI : T2Space P.M := P.t2
  ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (g : ℝ → SmoothRiemannianMetric I P.M)
    (hs : DifferentialGeometry.RicciFlow.IsSolutionOn (I := I)
        ({ metric := g } :
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := P.M)) X.D),
    g 0 = P.metric ∧
    (∀ t ∈ X.D.carrier, Compactness.CheegerGromov.Pointed.MetricComplete
      ((Compactness.Limits.flowOfMetric X.D P g hs).atTime t)) ∧
    Foundations.MetricInnerPullbackTendsto (Φ.compSubseq φ hφ) g ∧
    RmConvergence Φ φ g ∧ TensorConvergence Φ φ g ∧ Control Φ φ g ∧ SliceModels Φ φ g ∧
    ∀ G : ℝ → SmoothRiemannianMetric I P.M, EqOn G g X.D.carrier →
      (∀ K : Set P.M, IsCompact K → ∀ p : ℕ, ∀ u v : ℝ, Set.Icc u v ⊆ X.D.carrier →
        ∀ ε : ℝ, 0 < ε → ∃ N, ∀ k ≥ N, ∀ t ∈ Set.Icc u v, chartError Φ (φ k) G K p t < ε) ∧
      ∀ hG : DifferentialGeometry.RicciFlow.IsSolutionOn (I := I)
        ({ metric := G } :
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := P.M)) X.D,
        ∃ H : Foundations.SmoothCGHConverges X (Compactness.Limits.flowOfMetric X.D P G hG) (σ ∘ φ),
          ∀ k, H.spatial.maps.map k = Φ.map (φ k)

theorem marked_of_open_bounds
    (mc : Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (I := I) (X.atZero (I := I)))
    (Phi : Foundations.PointedCGHMaps (I := I) X mc.limit mc.subseq)
    (bf : BumpFamily (I := I) Phi)
    (hsrc : SourceIsSigmaCompact (I := I) Phi) (htgt : TargetIsSigmaCompact (I := I) Phi)
    {a b : Real} (hzero_mem : (0 : Real) ∈ Set.Ioo a b)
    (hD : X.D = Analysis.TimeInterval.RealTimeInterval.openInterval a b 0 hzero_mem)
    (cLow : Nat -> Real) (hcLow : forall n, 0 < cLow n)
    (hbound : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
      forall n k : Nat, forall t : Real,
        t ∈ Analysis.TimeInterval.RealTimeInterval.openWindow a b 0 n ->
        forall (y : Foundations.SourceDomain (I := I) Phi k)
          (v : letI : TopologicalSpace (Foundations.SourceDomain (I := I) Phi k) :=
                Foundations.sourceDomTop (I := I) Phi k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Phi k) :=
                Foundations.sourceDomCharted (I := I) Phi k
            TangentSpace I y),
          cLow n * mc.limit.metric.inner (y : mc.limit.M) v v <=
            letI : TopologicalSpace (Foundations.SourceDomain (I := I) Phi k) :=
              Foundations.sourceDomTop (I := I) Phi k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Phi k) :=
              Foundations.sourceDomCharted (I := I) Phi k
            letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Phi k) :=
              Foundations.sourceDomSmooth (I := I) Phi k
            (sourceMetric (I := I) Phi k t).inner y v v)
    (hcovTail : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : T2Space mc.limit.M := mc.limit.t2
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      forall n q : Nat, exists C : Real, forall (k : Nat) (t : Real),
        t ∈ Analysis.TimeInterval.RealTimeInterval.openWindow a b 0 n ->
        forall z : mc.limit.M, z ∈ bf.grow k ->
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
            (gSeqExt (I := I) Phi mc.limit.metric bf hsrc k t)
              mc.limit.metric z <= C)
    (hlipTail : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : T2Space mc.limit.M := mc.limit.t2
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      forall n p : Nat, exists Lt : Real, 0 <= Lt /\
        forall (k : Nat) (s t : Real),
          s ∈ Analysis.TimeInterval.RealTimeInterval.openWindow a b 0 n ->
          t ∈ Analysis.TimeInterval.RealTimeInterval.openWindow a b 0 n ->
          forall q : Nat, q <= p -> forall z : mc.limit.M, z ∈ bf.grow k ->
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q
              (gSeqExt (I := I) Phi mc.limit.metric bf hsrc k s)
              (gSeqExt (I := I) Phi mc.limit.metric bf hsrc k t)
              mc.limit.metric z <= Lt * |s - t|)
    (hlipSource : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : T2Space mc.limit.M := mc.limit.t2
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      forall n k : Nat,
        letI : TopologicalSpace (Foundations.SourceDomain (I := I) Phi k) :=
          Foundations.sourceDomTop (I := I) Phi k
        letI : ChartedSpace H (Foundations.SourceDomain (I := I) Phi k) :=
          Foundations.sourceDomCharted (I := I) Phi k
        letI : T2Space (Foundations.SourceDomain (I := I) Phi k) :=
          Foundations.sourceDomT2 (I := I) Phi k
        letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Phi k) :=
          Foundations.sourceDomSmooth (I := I) Phi k
        letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Phi k) :=
          Foundations.sourceDomSigmaOf (I := I) Phi k (hsrc k)
        letI : SigmaCompactSpace ↥(Foundations.sourceOpen (I := I) Phi k) :=
          Foundations.sourceDomSigmaOf (I := I) Phi k (hsrc k)
        letI : T2Space ↥(Foundations.sourceOpen (I := I) Phi k) := Foundations.sourceDomT2 (I := I) Phi k
        forall C : Set (Foundations.SourceDomain (I := I) Phi k), IsCompact C -> forall p : Nat,
          exists Ls : Real, 0 <= Ls /\
            forall (s t : Real),
              s ∈ Analysis.TimeInterval.RealTimeInterval.openWindow a b 0 n ->
              t ∈ Analysis.TimeInterval.RealTimeInterval.openWindow a b 0 n ->
              forall q : Nat, q <= p ->
                forall y : Foundations.SourceDomain (I := I) Phi k, y ∈ C ->
                  DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q
                    (sourceMetric (I := I) Phi k s)
                    (sourceMetric (I := I) Phi k t)
                    (sourceMetricRestriction (I := I) Phi mc.limit.metric k) y <=
                      Ls * |s - t|)
    (hcp : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : T2Space mc.limit.M := mc.limit.t2
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      forall K : Set mc.limit.M, IsCompact K -> forall eps : Real, 0 < eps ->
        exists k0 : Nat, forall k : Nat, k0 <= k -> K ⊆ Phi.source k /\
          (letI : TopologicalSpace (Foundations.SourceDomain (I := I) Phi k) :=
              Foundations.sourceDomTop (I := I) Phi k
           letI : ChartedSpace H (Foundations.SourceDomain (I := I) Phi k) :=
              Foundations.sourceDomCharted (I := I) Phi k
           letI : T2Space (Foundations.SourceDomain (I := I) Phi k) := Foundations.sourceDomT2 (I := I) Phi k
           letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Phi k) :=
              Foundations.sourceDomSmooth (I := I) Phi k
           letI : SigmaCompactSpace (Foundations.SourceDomain (I := I) Phi k) :=
              Foundations.sourceDomSigmaOf (I := I) Phi k (hsrc k)
           DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) (Foundations.sourceCompactSet (I := I) Phi k K) 0
             (sourceMetric (I := I) Phi k 0)
             (sourceMetricRestriction (I := I) Phi (k := k) mc.limit.metric)
             (sourceMetricRestriction (I := I) Phi mc.limit.metric k) < eps)) :
    Marked X mc.limit mc.subseq Phi := by
  let : TopologicalSpace mc.limit.M := mc.limit.topology
  let : ChartedSpace H mc.limit.M := mc.limit.charted
  let : T2Space mc.limit.M := mc.limit.t2
  let : IsManifold I ∞ mc.limit.M := mc.limit.smooth
  let : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
  let : IsManifold I 1 mc.limit.M :=
    IsManifold.of_le (I := I) (M := mc.limit.M) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) <= ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) mc.limit.M := by
    change IsManifold I ∞ mc.limit.M
    infer_instance
  obtain ⟨co⟩ := exists_openMetricConvergenceData_of_bounds (I := I) (Φ := Phi)
    (R := mc.limit.metric) (bf := bf) (hsrc := hsrc) (htgt := htgt)
    hzero_mem cLow hcLow hbound hcovTail hlipTail hlipSource
  have hsol := OpenMetricConvergenceData.isSolution (htgt := htgt) (I := I) (Φ := Phi)
    hzero_mem hD co cLow hcLow hbound hcovTail
  have hzero : co.gInf 0 = mc.limit.metric :=
    OpenMetricConvergenceData.gInf_zero_eq (I := I) Phi mc.limit.metric bf hsrc co
      hzero_mem mc.limit.metric
      (conv0_of_cp (I := I) Phi mc.limit.metric hsrc mc.limit.metric hcp)
  have hscalarRaw := OpenMetricConvergenceData.scalar_convergence (htgt := htgt) (I := I) (Φ := Phi)
    hzero_mem hD co cLow hcLow hbound hcovTail
  have hricciRaw := OpenMetricConvergenceData.ricci_convergence (htgt := htgt) (I := I) (Φ := Phi)
    hzero_mem hD co cLow hcLow hbound hcovTail
  have hricRaw := OpenMetricConvergenceData.ricNorm_convergence (htgt := htgt) (I := I) (Φ := Phi)
    hzero_mem hD co cLow hcLow hbound hcovTail
  have hm := OpenMetricConvergenceData.metric_convergence (I := I) Phi hzero_mem hD co
  refine ⟨co.φ, co.strictMono, co.gInf, hsol, hzero, ?_, hm,
    riemann_converges Phi hzero_mem hD co, tensor_converges Phi hzero_mem hD co,
    control Phi htgt hzero_mem hD co, slice_models Phi hzero_mem hD co, ?_⟩
  · intro t ht
    have htOpen : t ∈ Set.Ioo a b := by
      simpa only [hD, Analysis.TimeInterval.RealTimeInterval.openInterval] using ht
    have hcExt : forall n : Nat, 0 < min (cLow n) 1 :=
      fun n => lt_min (hcLow n) one_pos
    have hseq : forall (n k : Nat) (s : Real),
        s ∈ Analysis.TimeInterval.RealTimeInterval.openWindow a b 0 n ->
          forall (x : mc.limit.M) (v : TangentSpace I x),
            min (cLow n) 1 * mc.limit.metric.inner x v v <=
              (gSeqExt (I := I) Phi mc.limit.metric bf hsrc (co.φ k) s).inner x v v := by
      intro n k s hs x v
      exact gSeqExt_lower (I := I) Phi mc.limit.metric bf hsrc
        (cLow n) (Analysis.TimeInterval.RealTimeInterval.openWindowLeft a 0 n)
        (Analysis.TimeInterval.RealTimeInterval.openWindowRight b 0 n) (hcLow n)
        (fun j u hu => hbound n j u hu) (co.φ k) s hs x v
    have hcomplete := OpenMetricConvergenceData.complete_at (I := I) Phi mc.limit_complete co
      (fun n => min (cLow n) 1) hcExt hseq htOpen
    change Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ mc.limit with metric := co.gInf t } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I))
    exact hcomplete

  · intro G hG
    have uniform : ∀ K : Set mc.limit.M, IsCompact K → ∀ p : ℕ, ∀ u v : ℝ,
        Set.Icc u v ⊆ X.D.carrier → ∀ ε : ℝ, 0 < ε →
        ∃ N, ∀ k ≥ N, ∀ t ∈ Set.Icc u v, chartError Phi (co.φ k) G K p t < ε := by
      intro K hK p u v huv ε hε
      have ho : Set.Icc u v ⊆ Set.Ioo a b := by
        simpa only [hD, Analysis.TimeInterval.RealTimeInterval.openInterval] using huv
      obtain ⟨n, hn⟩ := Analysis.TimeInterval.RealTimeInterval.exists_window_superset hzero_mem ho
      let coN := OpenMetricConvergenceData.atWindow Phi co n
      have heq : ∀ t : ℝ,
          t ∈ Set.Icc (Analysis.TimeInterval.RealTimeInterval.openWindowLeft a 0 n)
            (Analysis.TimeInterval.RealTimeInterval.openWindowRight b 0 n) →
          G t = coN.gInf t := by
        intro t ht
        apply hG
        simpa only [hD, Analysis.TimeInterval.RealTimeInterval.openInterval] using
          Analysis.TimeInterval.RealTimeInterval.openWindow_subset hzero_mem n ht
      obtain ⟨k₀,hk₀⟩ := restrictPullback_derivNormSupOn_tendsto_zero (I := I)
        Phi mc.limit.metric bf hsrc _ _ coN G heq K hK p ε hε
      exact ⟨k₀, fun k hk t ht => hk₀ k hk t (hn ht)⟩
    refine ⟨uniform, ?_⟩
    intro hsolG
    let L := Compactness.Limits.flowOfMetric (I := I) X.D mc.limit G hsolG
    let F : Foundations.PointedCGHMaps (I := I) X (L.atTime 0) (mc.subseq ∘ co.φ) :=
      { partialDiffeomorph := fun k => Phi.partialDiffeomorph (co.φ k)
        source_exhausts := (Phi.compSubseq co.φ co.strictMono).source_exhausts
        base_mem := fun k => Phi.base_mem (co.φ k)
        basepoint_map := fun k => Phi.basepoint_map (co.φ k) }
    have hmG : Foundations.MetricPullbackTendsto (L := L) F := by
      intro t ht x v w
      change Filter.Tendsto _ Filter.atTop (nhds ((G t).inner x v w))
      rw [hG ht]
      exact hm t ht x v w
    have hrG : Foundations.RicciPullbackTendsto (L := L) F := by
      have hr := Foundations.MetricRicciPullbackTendsto.congr_metric (I := I)
        (Φ := Phi.compSubseq co.φ co.strictMono) (g₁ := co.gInf) (g₂ := G)
        (fun _ ht => (hG ht).symm) hricciRaw
      intro t ht x v w
      exact hr t ht x v w
    have hsG : Foundations.ScalarPullbackTendsto (L := L) F := by
      intro t ht x
      change Filter.Tendsto _ Filter.atTop (nhds (metricScalarAt (I := I) (G t) x))
      rw [hG ht]
      exact hscalarRaw t ht x
    have hnG : Foundations.RicNormPullback (L := L) F := by
      intro t ht x
      change Filter.Tendsto _ Filter.atTop (nhds (normSq0S (I := I) (G t) x 2
        (metricRicci (I := I) (G t) x)))
      rw [hG ht]
      exact hricRaw t ht x
    exact ⟨Foundations.SmoothCGHConverges.ofRestrictPullback (I := I) (L := L)
      F hmG hsG hrG hnG (fun k => hsrc (co.φ k))
      (fun k _ => sourceMetricRestriction (I := I) Phi mc.limit.metric (co.φ k))
      G uniform, fun _ => rfl⟩



end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open

end
