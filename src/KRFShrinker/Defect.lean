/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/BackwardFlowRigidity.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for H03: use the closed ancient Kähler flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/
import KRFShrinker.Flux
import KRFShrinker.Integrated
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import DifferentialGeometry.Analysis.Integration.Integral.SubtypeSupport

/-! # Vanishing of the complete weak defect for expanding distance cutoffs -/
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
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F J κ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set
open scoped NNReal
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Analysis.Integration.Measure.Chart

local notation "E₀" => EuclideanSpace ℝ (Fin n)
local notation "N₀" => Module.finrank ℝ E₀
local notation "W₀" => Icc (1/2 : ℝ) 2
variable (c : Seed B) (p : M) {σ : ℕ → ℕ} {ℓ : ℝ → (space c).M → ℝ}
private local instance : MeasurableSpace (space c).M := borel (space c).M
private local instance : BorelSpace (space c).M := ⟨rfl⟩


theorem tensor_mass (hl : WindowLimit c p σ ℓ) (hmass : WindowMass c p ℓ)
    (μ : MeasureTheory.Measure (W₀)) [IsFiniteMeasure μ]
    (ψ : C(W₀, ℝ))
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    (a : ι → NNReal) (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun i => ∫ theta : W₀, ψ theta *
      ∫ x : (space c).M, perelmanDensity (N₀) theta (ℓ theta) x *
        Analysis.Calculus.Cutoff.Profile.evalue
          ((a i : ℝ≥0∞) * riemannianEDistOf (reference c) (space c).basepoint x)
        ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) ((limit c).metric (0 - theta)) ∂μ)
      l (𝓝 ((∫ theta, ψ theta ∂μ) * (asymptoticReducedVolume F.S 0 p).toReal)) := by
  let : ConnectedSpace (space c).M := c.targetConn
  let R := reference c
  let g : W₀ → SmoothRiemannianMetric (𝓡 n) (space c).M := fun theta => (limit c).metric (0 - theta)
  let u : W₀ → (space c).M → ℝ := fun theta =>
    perelmanDensity (N₀) theta (ℓ theta)
  let χ : ι → (space c).M → ℝ := fun i x => Analysis.Calculus.Cutoff.Profile.evalue
    ((a i : ℝ≥0∞) * riemannianEDistOf R (space c).basepoint x)
  let w : ι → W₀ × (space c).M → ℝ := fun i z =>
    χ i z.2 * (ψ z.1 * (Analysis.Integration.Measure.riemannianVolumeDensity R (g z.1) z.2 * u z.1 z.2))
  have hm : Integrable (fun z : W₀ × (space c).M =>
      Analysis.Integration.Measure.riemannianVolumeDensity R (g z.1) z.2 * u z.1 z.2)
      (μ.prod (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R)) :=
    integrable_density c p hl hmass μ R
  have hp := hm.bdd_mul (c := ‖ψ‖) (ψ.continuous.comp continuous_fst).aestronglyMeasurable
    (Eventually.of_forall fun z => ψ.norm_coe_le_norm z.1)
  have hi (i : ι) : Integrable (w i)
      (μ.prod (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R)) := by
    have hc : Continuous (fun z : W₀ × (space c).M => χ i z.2) :=
      Analysis.Calculus.Cutoff.Profile.continuous_evalue.comp
        ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
          ((continuous_riemannianEDist R (space c).basepoint).comp continuous_snd))
    exact hp.bdd_mul (c := 1) hc.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Analysis.Calculus.Cutoff.Profile.evalue_mem_Icc _).1]
      exact (Analysis.Calculus.Cutoff.Profile.evalue_mem_Icc _).2)
  have hlimit : Tendsto (fun i => ∫ z, w i z
      ∂μ.prod (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R)) l
      (𝓝 ((∫ theta, ψ theta ∂μ) * (asymptoticReducedVolume F.S 0 p).toReal)) :=
    cutoff_mass c p hl hmass μ R ψ a ha
  have heq (i : ι) : (∫ z, w i z
      ∂μ.prod (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R)) =
      ∫ theta, ψ theta * ∫ x, u theta x * χ i x
        ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g theta) ∂μ := by
    have hf : Integrable (fun z : W₀ × (space c).M =>
        Analysis.Integration.Measure.riemannianVolumeDensity R (g z.1) z.2 • (ψ z.1 * (u z.1 z.2 * χ i z.2)))
        (μ.prod (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R)) := by
      apply (hi i).congr
      filter_upwards [] with z
      dsimp only [w]
      rw [smul_eq_mul]
      ring
    calc
      _ = ∫ z, Analysis.Integration.Measure.riemannianVolumeDensity R (g z.1) z.2 • (ψ z.1 * (u z.1 z.2 * χ i z.2))
          ∂μ.prod (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R) := by
        apply integral_congr_ae
        filter_upwards [] with z
        dsimp only [w]
        rw [smul_eq_mul]
        ring
      _ = ∫ theta, ∫ x, ψ theta * (u theta x * χ i x)
          ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g theta) ∂μ :=
        Analysis.Integration.Measure.integral_prod_volumeDensity_smul μ R g (fun z => ψ z.1 * (u z.1 z.2 * χ i z.2)) hf
      _ = _ := by simp only [integral_const_mul]
  simp_rw [heq] at hlimit
  exact hlimit

theorem cutoff_defect (hl : WindowLimit c p σ ℓ) (hmass : WindowMass c p ℓ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψs : tsupport ψ ⊆ Ioo (1/2 : ℝ) 2)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    (a : ι → ℝ≥0) (ha : Tendsto a l (𝓝 0)) :
    let u := fun t => perelmanDensity (N₀) t (ℓ t)
    let g := fun t => (limit c).metric (0 - t)
    let χ := fun i x => Analysis.Calculus.Cutoff.Profile.evalue
      ((a i : ℝ≥0∞) * riemannianEDistOf (reference c) (space c).basepoint x)
    Tendsto (fun i =>
      (∫ t, deriv ψ t * ∫ x, u t x * χ i x
        ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g t)) -
      ∫ t, ψ t * ∫ x, (g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) (χ i) x)
        ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g t)) l (𝓝 0) := by
  let μ : MeasureTheory.Measure (W₀) := volume.comap Subtype.val
  let _ : IsFiniteMeasure μ := by
    let _ : MeasureSpace (W₀) := Measure.Subtype.measureSpace
    constructor
    change (volume.comap (Subtype.val : W₀ → ℝ)) univ < ⊤
    rw [← Measure.Subtype.volume_def, Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top
  let ψ₀ : C(W₀, ℝ) := ⟨fun t => ψ t, hψ.continuous.comp continuous_subtype_val⟩
  let ψ₁ : C(W₀, ℝ) := ⟨fun t => deriv ψ t,
    (hψ.continuous_deriv le_rfl).comp continuous_subtype_val⟩
  have hm := tensor_mass c p hl hmass μ ψ₁ a ha
  have hz : (∫ t : W₀, ψ₁ t ∂μ) = 0 := by
    change (∫ t : W₀, deriv ψ t ∂volume.comap Subtype.val) = 0
    rw [integral_subtype_comap measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1/2 : ℝ) ≤ 2)]
    rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => hψ.differentiable (by norm_num) t)
      ((hψ.continuous_deriv le_rfl).intervalIntegrable (1/2) 2)]
    have ha0 : ψ (1/2) = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hψs h).1.false)
    have hb0 : ψ 2 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hψs h).2.false)
    rw [ha0, hb0, sub_self]
  rw [hz, zero_mul] at hm
  have hf := cutoff_flux c p hl hmass μ ψ₀ a ha
  have hresult := hm.sub hf
  simp only [sub_zero] at hresult
  have hψcc : tsupport ψ ⊆ W₀ := hψs.trans Ioo_subset_Icc_self
  have hdcc : tsupport (deriv ψ) ⊆ W₀ := tsupport_deriv_subset.trans hψcc
  have heq (φ : ℝ → ℝ) (f : ℝ → ℝ) (hs : tsupport φ ⊆ W₀) :
      (∫ t : W₀, φ t * f t ∂μ) = ∫ t, φ t * f t := by
    exact Analysis.integral_subtype_comap_smul_eq_of_tsupport_subset φ f hs
  convert hresult using 1
  funext i
  congr 1
  · rw [← heq (deriv ψ) _ hdcc]
    apply integral_congr_ae
    filter_upwards [] with theta
    simp only [ψ₁, ContinuousMap.coe_mk]
  · rw [← heq ψ _ hψcc]
    apply integral_congr_ae
    filter_upwards [] with theta
    simp only [ψ₀, ContinuousMap.coe_mk]

end Backward
end AncientKRF
end
