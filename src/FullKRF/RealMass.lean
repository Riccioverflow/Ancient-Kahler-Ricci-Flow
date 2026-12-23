import FullKRF.RealExtract
import FullKRF.RealTight
import DifferentialGeometry.Geometry.Metric.Convergence.Scaling
import DifferentialGeometry.Geometry.Metric.Convergence.Restriction

/-! Diagonal convergence on compact sets, adapted from H03 KRFBackward.Models. -/

noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

set_option maxHeartbeats 1600000
universe u
namespace AncientKRF
namespace RealBackward
open scoped Eternal
variable {n : ℕ} [NeZero n]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {κ A : ℝ}
  (B : Train F κ)

variable {B} (c : Seed B)

open DifferentialGeometry.Geometry.Metric.Convergence

theorem diagonal_models (t : ℝ) (ht : t < 1) :
    Models (metric c t) (fun i => pull c (diag c i) t) := by
  obtain ⟨j,hj⟩ := covers t ht
  obtain ⟨f,hf,he⟩ := factor c j
  rw [metric_eq c j hj]
  let φ : ℕ → ℕ := fun i => f (i - j)
  have hφ : Tendsto φ atTop atTop := by
    apply hf.tendsto_atTop.comp
    exact tendsto_atTop.2 fun n => (eventually_ge_atTop (n+j)).mono fun i hi => by
      change n ≤ i - j
      omega
  refine ((row c j).models t hj).reindex hφ ?_
  filter_upwards [eventually_ge_atTop j] with i hi
  have hd : diag c i = (row c j).σ (φ i) := by
    unfold φ
    rw [← he, Nat.sub_add_cancel hi]
  rw [hd]

end RealBackward
end AncientKRF
end

/-! # Conservation of the limiting reduced mass on the comparison window
Adapted from H03-continue KRFSpacetime.{Reslice,Mass,Density}.
-/

/-! # Canonical pointed comparison at each fixed backward time

The original train is sampled at Tᵢτ and the limit metric is divided by τ.
The maps are the original diagonal maps restricted to any further subsequence.
-/

noncomputable section
open Bundle Manifold Filter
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
universe u
namespace AncientKRF
namespace RealBackward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {κ A : ℝ}
  {B : Train F κ}

open RealReduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

open Set

open DifferentialGeometry.Geometry.Metric.Convergence

variable {τ : ℝ} {σ : ℕ → ℕ}

/-- Rescale the entire comparison by a fixed positive time ratio. -/
def ratioSeq (c : Seed B) (hτ : 0 < τ) : PointedRiemannianSeq.{u} (𝓡 n) where
  obj i := {
    M := M
    basepoint := B.p (index c i)
    metric := Reduced.slice F 0 (mul_pos (B.pos (index c i)) hτ)
  }

def ratioPoint (c : Seed B) (hτ : 0 < τ) : PointedRiemannianManifold.{u} (𝓡 n) :=
  {space c with metric := scaleMetric τ⁻¹ (inv_pos.mpr hτ) ((limit c).metric (-τ))}

def ratioMaps (c : Seed B) (hτ : 0 < τ) (hσ : StrictMono σ) :
    PointedRiemannianConvergenceMaps (ratioSeq c hτ) (ratioPoint c hτ) σ where
  partialDiffeomorph i := c.compactness.maps.partialDiffeomorph (diag c (σ i))
  source_exhausts := c.compactness.maps.source_exhausts.comp_subseq ((diag_mono c).comp hσ)
  base_mem i := c.compactness.maps.base_mem (diag c (σ i))
  basepoint_map i := c.compactness.maps.basepoint_map (diag c (σ i))

theorem ratio_complete (c : Seed B) (hτ : 0 < τ) : MetricComplete (ratioPoint c hτ) :=
  (RiemannianMetricComplete.scaleMetric
    ((full c).complete (-τ) (neg_lt_zero.mpr hτ)) _ (inv_pos.mpr hτ)).complete

theorem ratio_metric (c : Seed B) (hτ : 0 < τ) (i : ℕ) :
    (ratioSeq c hτ |>.obj i).metric =
      scaleMetric τ⁻¹ (inv_pos.mpr hτ) ((B.term (index c i)).metric (-τ+1)) := by
  change Reduced.slice F 0 (mul_pos (B.pos (index c i)) hτ) = _
  rw [Reduced.slice,Train.term,F.dilate_metric,add_sub_cancel_right,mul_neg,zero_sub]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [scaleMetric_inner, mul_inv_rev, mul_assoc]

/-- This supplies exactly the canonical-domain property needed for convergence
of integrals. There is no further compactness extraction here. -/
theorem ratio_convergence (c : Seed B) (hτ : 0 < τ) (hσ : StrictMono σ) :
    ∃ C : MetricConvergenceData (ratioMaps c hτ hσ),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData (ratioMaps c hτ hσ) i := by
  let t := -τ + 1
  obtain ⟨G,hG,he⟩ := diagonal_models c t (time_shift (neg_lt_zero.mpr hτ))
  let H := fun i => scaleMetric τ⁻¹ (inv_pos.mpr hτ) (G (σ i))
  let P := ratioPoint c hτ
  let Φ := ratioMaps c hτ hσ
  have hc : MetricCInfConvergenceOnCompacts H P.metric P.metric :=
    metricCInfConvOnCompacts_scale_all _ (inv_pos.mpr hτ) _ _ _ (hG.comp_subseq hσ)
  have hloc : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set P.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Φ.source i ∧
        ∀ x ∈ U, ∀ v w : TangentSpace (𝓡 n) x,
          (H i).inner x v w = ((ratioSeq c hτ).obj (σ i)).metric.inner (Φ.map i x)
            (mfderiv (𝓡 n) (𝓡 n) (Φ.map i) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ.map i) x w) := by
    intro K hK
    obtain ⟨N,hN⟩ := (maps c).source_subset hK
    filter_upwards [hσ.tendsto_atTop.eventually (he K hK),eventually_ge_atTop N] with i hi hi'
    obtain ⟨U,hU,hKU,hinner⟩ := hi
    have hs := hN _ (hi'.trans (((diag_mono c).comp hσ).id_le i))
    refine ⟨U ∩ (maps c).source (diag c (σ i)), hU.inter ((maps c).source_open _),
      Set.subset_inter hKU hs,Set.inter_subset_right,?_⟩
    intro x hx v w
    rw [ratio_metric c hτ (σ i)]
    exact congrArg (fun r : ℝ => τ⁻¹ * r) (hinner x hx.1 v w)
  obtain ⟨C,hC,_⟩ := exists_canonicalMetricConvergenceData_of_metric_extension Φ H hc hloc
  exact ⟨C,hC⟩

end RealBackward
end AncientKRF
end

/-! # The entire window has the same limiting reduced mass

The measure at each τ is evaluated with g∞(-τ)/τ, so the fixed prefactor
built into normalizedShrinkerMass is the correct one. This argument uses
only integral convergence, tightness and H03's one-sided pole theorem.
-/

noncomputable section
open Bundle Manifold Filter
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
universe u
namespace AncientKRF
namespace RealBackward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {κ A : ℝ}
  {B : Train F κ}

open RealReduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

/-- The H03 tightness proof works for the resliced metric spaces as well. -/
theorem mass_at_ratio (c : Seed B) (p : M) (hp : ∀ i, B.p i = p)
    (hdim : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (f : (space c).M → ℝ)
    (hf : ∀ x, Tendsto (fun i => L c p (σ i) τ x) atTop (𝓝 (f x))) :
    normalizedShrinkerMass (scaleMetric τ⁻¹ (inv_pos.mpr hτ) ((limit c).metric (-τ))) f =
      asymptoticReducedVolume F.S 0 p := by
  let P := ratioPoint c hτ
  let Φ := ratioMaps c hτ hσ
  let N := Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  let A := perelmanDensityPrefactor N 1
  let T := fun i => B.T (index c i) * τ
  have ht (i : ℕ) : 0 < T i := mul_pos (B.pos _) hτ
  have hlarge : Tendsto (fun i => T (σ i)) atTop atTop :=
    ((full c).scales.comp hσ.tendsto_atTop).atTop_mul_const hτ
  let fs : ℕ → M → ℝ≥0∞ := fun i => Reduced.weight F 0 p (T i)
  have hm (i : ℕ) : Measurable (fs i) := weight_measurable B.control le_rfl (ht i) p
  have hc : Tendsto (fun i => ∫⁻ y, fs (σ i) y
      ∂riemannianVolumeMeasure (𝓡 n) M (Reduced.slice F 0 (ht (σ i))))
      atTop (𝓝 (asymptoticReducedVolume F.S 0 p)) := by
    apply ((volume_limit B.control le_rfl p).comp hlarge).congr'
    exact Eventually.of_forall fun i => (Reduced.weight_total F 0 p (ht (σ i))).symm
  have hlim (x : P.M) : Tendsto (fun i => fs (σ i) (Φ.map i x))
      atTop (𝓝 (ENNReal.ofReal (perelmanDensity N 1 f x))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := A)).mul (Real.continuous_exp.continuousAt.tendsto.comp (hf x).neg))
  obtain ⟨C,hC⟩ := ratio_convergence c hτ hσ
  rw [KappaSolutions.normalizedShrinkerMass_eq_lintegral_perelmanDensity_one]
  apply Φ.lintegral_eq_of_tendsto_of_tightness C hC (ratio_complete c hτ) fs hm
    (fun _ _ => ⟨ENNReal.ofReal A,ENNReal.ofReal_ne_top,Eventually.of_forall
      (fun i x _ => weight_bounded B.control le_rfl (ht (σ i)) p (Φ.map i x))⟩)
    hlim hc
  intro ε hε
  obtain ⟨K,hk,k⟩ := Propagation.cap_of_decay B.decay
  have hn : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hdim
  obtain ⟨R,hR⟩ := tight B.control k hk hn hε
  refine ⟨R,Eventually.of_forall fun i => ?_⟩
  change (∫⁻ y in (riemannianBallOf (Reduced.slice F 0 (ht (σ i))) (B.p (index c (σ i))) R)ᶜ,
    Reduced.weight F 0 p (T (σ i)) y
    ∂riemannianVolumeMeasure (𝓡 n) M (Reduced.slice F 0 (ht (σ i)))) ≤ ε
  rw [hp]
  exact (hR 0 le_rfl _ (ht (σ i)) p).le

def WindowMass (c : Seed B) (p : M) (ℓ : ℝ → (space c).M → ℝ) : Prop :=
  ∀ τ ∈ Icc (1/2 : ℝ) 2, ∀ hτ : 0 < τ,
    normalizedShrinkerMass (scaleMetric τ⁻¹ (inv_pos.mpr hτ) ((limit c).metric (-τ))) (ℓ τ) =
    asymptoticReducedVolume F.S 0 p

theorem mass_on_window (c : Seed B) (p : M) (hp : ∀ i, B.p i = p)
    (hdim : 2 ≤ n) (σ : ℕ → ℕ) (ℓ : ℝ → (space c).M → ℝ)
    (hl : WindowLimit c p σ ℓ) : WindowMass c p ℓ := by
  intro τ hmem hτ
  apply mass_at_ratio c p hp hdim hτ hl.1 (ℓ τ)
  intro x
  exact (hl.2.2 {x} isCompact_singleton).tendsto_at (x := (τ,x)) ⟨hmem,mem_singleton x⟩

end RealBackward
end AncientKRF
end

/-! # Conserved integral on the actual limit metric -/

noncomputable section
open Bundle Manifold Filter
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
universe u
namespace AncientKRF
namespace RealBackward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {κ A : ℝ}
  {B : Train F κ}

open RealReduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

open Set

variable (c : Seed B)

local instance : MeasurableSpace (space c).M := borel (space c).M
local instance : BorelSpace (space c).M := ⟨rfl⟩

/-- With the time-dependent density and the unscaled volume form the total
integral is the original asymptotic reduced volume, even at the two ends. -/
theorem density_integral (p : M) {ℓ : ℝ → (space c).M → ℝ} (hm : WindowMass c p ℓ)
    {τ : ℝ} (ht : τ ∈ Icc (1/2 : ℝ) 2) :
    (∫⁻ x, ENNReal.ofReal (perelmanDensity n τ (ℓ τ) x)
        ∂riemannianVolumeMeasure (𝓡 n) (space c).M ((limit c).metric (-τ))) =
      asymptoticReducedVolume F.S 0 p := by
  have hτ : 0 < τ := by linarith only [ht.1]
  have he := hm τ ht hτ
  rw [KappaSolutions.normalizedShrinkerMass_scaleMetric_inv_eq_lintegral_perelmanDensity _ hτ,
    finrank_euclideanSpace_fin] at he
  exact he

theorem window_pointwise (p : M) {σ : ℕ → ℕ} {ℓ : ℝ → (space c).M → ℝ}
    (hl : WindowLimit c p σ ℓ) {τ : ℝ} (ht : τ ∈ Icc (1/2 : ℝ) 2) (x : (space c).M) :
    Tendsto (fun i => L c p (σ i) τ x) atTop (𝓝 (ℓ τ x)) :=
  (hl.2.2 {x} isCompact_singleton).tendsto_at (x := (τ,x)) ⟨ht,mem_singleton x⟩

end RealBackward
end AncientKRF
end
