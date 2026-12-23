import DifferentialGeometry.Geometry.Curvature.Convergence.Ricci
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence

/-! # Uniform estimates on the entire null space of a pointed metric limit
Adapted from DifferentialGeometry.Geometry.Curvature.Convergence.Ricci.
See NOTICE-DifferentialGeometry. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
namespace AncientKRF.Transfer
set_option maxHeartbeats 1900000
open _root_.Bundle Filter _root_.Manifold Set
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
open scoped _root_.Topology ContDiff _root_.Manifold

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

variable {X : Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  (Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq)

local instance pointedRicciLimitTopology : TopologicalSpace L.M := L.topology
local instance pointedRicciLimitCharted : ChartedSpace H L.M := L.charted
local instance pointedRicciLimitSmooth : IsManifold I ∞ L.M := L.smooth
local instance pointedRicciLimitT2 : T2Space L.M := L.t2
local instance pointedRicciLimitSigma : SigmaCompactSpace L.M := L.sigmaCompact

local instance pointedRicciApproxTopology (k : ℕ) :
    TopologicalSpace (X.obj k).M := (X.obj k).topology
local instance pointedRicciApproxCharted (k : ℕ) :
    ChartedSpace H (X.obj k).M := (X.obj k).charted
local instance pointedRicciApproxSmooth (k : ℕ) :
    IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
local instance pointedRicciApproxT2 (k : ℕ) : T2Space (X.obj k).M := (X.obj k).t2
local instance pointedRicciApproxSigma (k : ℕ) :
    SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact

local instance pointedRicciSourceTopology (k : ℕ) :
    TopologicalSpace (MetricSourceDomain (I := I) Phi k) := metricSourceDomainTopology Phi k
local instance pointedRicciSourceCharted (k : ℕ) :
    ChartedSpace H (MetricSourceDomain (I := I) Phi k) := metricSourceDomainChartedSpace Phi k
local instance pointedRicciSourceSmooth (k : ℕ) :
    IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) := metric_source_domain_smooth Phi k
local instance pointedRicciSourceT2 (k : ℕ) :
    T2Space (MetricSourceDomain (I := I) Phi k) := metric_source_domain_t2 Phi k
local instance pointedRicciSourceSigma (k : ℕ) :
    SigmaCompactSpace (MetricSourceDomain (I := I) Phi k) :=
  metric_source_domain_sigma_compact Phi k (PointedRiemannianConvergenceMaps.isSigmaCompact_source Phi k)

local instance pointedRicciTargetTopology (k : ℕ) :
    TopologicalSpace (MetricTargetDomain (I := I) Phi k) := metricTargetDomainTopology Phi k
local instance pointedRicciTargetCharted (k : ℕ) :
    ChartedSpace H (MetricTargetDomain (I := I) Phi k) := metricTargetDomainChartedSpace Phi k
local instance pointedRicciTargetSmooth (k : ℕ) :
    IsManifold I ∞ (MetricTargetDomain (I := I) Phi k) := metric_target_domain_smooth Phi k
local instance pointedRicciTargetT2 (k : ℕ) :
    T2Space (MetricTargetDomain (I := I) Phi k) := metric_target_domain_t2 Phi k
local instance pointedRicciTargetSigma (k : ℕ) :
    SigmaCompactSpace (MetricTargetDomain (I := I) Phi k) :=
  metric_target_domain_sigma_compact Phi k (PointedRiemannianConvergenceMaps.isSigmaCompact_target Phi k)

variable {Phi}

omit [CompleteSpace E] in
private theorem canonicalRicci_restrict (k : ℕ)
    (x : MetricSourceDomain (I := I) Phi k) (v : TangentSpace I x) :
    ricciTensor (I := I) (L.metric.restrictOpen (I := I) (metricSourceOpenSubset Phi k)) x v v =
      ricciTensor (I := I) L.metric (x : L.M) v v := by
  have h := DifferentialGeometry.Geometry.Curvature.RicciRestriction.ricciTensor_restrictOpen L.metric (metricSourceOpenSubset Phi k) x v v
  erw [mfderiv_subtype_val_apply] at h
  exact h

private theorem canonicalRicci_pullback (k : ℕ)
    (x : MetricSourceDomain (I := I) Phi k) (v : TangentSpace I x) :
    ricciTensor (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
          ((X.obj (subseq k)).metric.restrictOpen (I := I) (metricTargetOpenSubset Phi k))
          (metricSourceTargetDiffeomorph Phi k)) x v v =
      ricciTensor (I := I) (X.obj (subseq k)).metric (Phi.map k (x : L.M))
        (mfderiv I I (Phi.map k) (x : L.M) v)
        (mfderiv I I (Phi.map k) (x : L.M) v) := by
  rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ricciTensor_pullback]
  erw [DifferentialGeometry.Geometry.Curvature.RicciRestriction.ricciTensor_restrictOpen (X.obj (subseq k)).metric
    (metricTargetOpenSubset Phi k) (metricSourceTargetDiffeomorph Phi k x)
    (mfderiv I I (metricSourceTargetDiffeomorph Phi k) x v)
    (mfderiv I I (metricSourceTargetDiffeomorph Phi k) x v)]
  erw [mfderiv_subtype_val_apply, metric_source_target_diffeomorph_apply,
    metric_source_target_diffeomorph_mfderiv (I := I) Phi k x v]

theorem null_transfer
    (hconv : ∀ K : Set L.M, IsCompact K →
      metricSourceConvergesOn (I := I) Phi
        (CanonicalMetricCompactness.canonicalSourceData Phi) K 2)
    {K : Set L.M} (hk : IsCompact K) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v : TangentSpace I x, v ≠ 0 →
      ricciTensor L.metric x v v = 0 →
      let y := Phi.map k x
      let w := mfderiv I I (Phi.map k) x v
      ricciTensor (X.obj (subseq k)).metric y w w <
        a * (X.obj (subseq k)).metric.inner y w w := by
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let delta : ℝ := min 1 (min (1 / (2 * (n+1))) (a / (864 * (n+1))))
  have hd0 : 0 < delta := by dsimp only [delta]; positivity
  have hd1 : delta ≤ 1 := min_le_left _ _
  have hdn : n * delta ≤ 1 / 2 := by
    have ht : delta ≤ 1 / (2 * (n+1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hm := (le_div_iff₀ (by positivity : 0 < 2 * (n+1))).mp ht
    linarith
  have hdA : n * (432 * delta) < a / 2 := by
    have ht : delta ≤ a / (864 * (n+1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hm := (le_div_iff₀ (by positivity : 0 < 864 * (n+1))).mp ht
    linarith
  obtain ⟨k0,hk0⟩ := hconv K hk delta hd0
  filter_upwards [eventually_ge_atTop k0] with k hk' x hx v hv hz
  obtain ⟨hsource,hsup⟩ := hk0 k hk'
  let xu : MetricSourceDomain (I := I) Phi k := ⟨x, hsource hx⟩
  let gU := L.metric.restrictOpen (I := I) (metricSourceOpenSubset Phi k)
  let hU := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
    ((X.obj (subseq k)).metric.restrictOpen (I := I) (metricTargetOpenSubset Phi k))
    (metricSourceTargetDiffeomorph Phi k)
  have hcompact : IsCompact (metricSourceCompactSet (I := I) Phi k K) :=
    metric_source_compact_set_is_compact (I := I) Phi k hk hsource
  change DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I)
    (metricSourceCompactSet (I := I) Phi k K) 2 hU gU gU < delta at hsup
  have hjet (a : ℕ) (ha : a ≤ 2) : DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a hU gU gU xu ≤ delta := by
    have ht := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup (I := I) hcompact ha
      hU gU gU (x := xu) hx
    exact ht.trans hsup.le
  have hb := abs_ricciTensor_sub_le_of_metric_jets gU hU xu hd0.le hd1 hdn hjet v
  have hlim : ricciTensor (I := I) gU xu v v = ricciTensor (I := I) L.metric x v v :=
    canonicalRicci_restrict (Phi := Phi) k xu v
  have hpull : ricciTensor (I := I) hU xu v v =
      ricciTensor (I := I) (X.obj (subseq k)).metric (Phi.map k x)
        (mfderiv I I (Phi.map k) x v) (mfderiv I I (Phi.map k) x v) :=
    canonicalRicci_pullback (Phi := Phi) k xu v
  have hmetric : hU.inner xu v v =
      (X.obj (subseq k)).metric.inner (Phi.map k x)
        (mfderiv I I (Phi.map k) x v) (mfderiv I I (Phi.map k) x v) := by
    unfold hU
    erw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner (I := I)
      ((X.obj (subseq k)).metric.restrictOpen (I := I) (metricTargetOpenSubset Phi k))
      (metricSourceTargetDiffeomorph Phi k) xu v v]
    erw [SmoothRiemannianMetric.restrictOpen_inner, metric_source_target_diffeomorph_apply,
      metric_source_target_diffeomorph_mfderiv (I := I) Phi k xu v]
  have hg : 0 < gU.inner xu v v := gU.pos xu v hv
  have hm := metricQuadFormDiff_le_metricDerivNorm hU gU gU xu v
  change |hU.inner xu v v - gU.inner xu v v| ≤ n * metricDerivNorm 0 hU gU gU xu *
    gU.inner xu v v at hm
  have hh := hm.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (hjet 0 (by decide)) hn).trans hdn) hg.le)
  have hl : (1/2:ℝ) * gU.inner xu v v ≤ hU.inner xu v v := by
    linarith only [(abs_le.mp hh).1]
  rw [hlim,hz,sub_zero] at hb
  have hr := ((abs_le.mp hb).2).trans_lt (mul_lt_mul_of_pos_right hdA hg)
  dsimp only
  rw [← hpull,← hmetric]
  exact hr.trans_le (by linarith only [mul_le_mul_of_nonneg_left hl ha.le])

end AncientKRF.Transfer
end
