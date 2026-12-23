import FullKRF.RealDensity
import DifferentialGeometry.Analysis.Integration.Integral.GradientCutoff
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import DifferentialGeometry.Analysis.Integration.Integral.SubtypeSupport

/-! # Control of the boundary term with compactly supported tests
Adapted from H03-continue KRFShrinker.{Flux,Integrated,Defect}.
-/

/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/BackwardFlowDensityFlux and BackwardFlowRigidity.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for the real case use the closed ancient Ricci flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/

/-! # The boundary flux vanishes under distance cutoff exhaustion -/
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
set_option maxHeartbeats 850000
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


private theorem flux_control (hl : WindowLimit c p σ ℓ) (hmass : WindowMass c p ℓ)
    (μ : MeasureTheory.Measure (W₀)) [IsFiniteMeasure μ]
    (ψ : C(W₀, ℝ)) :
    let f : NNReal → W₀ × (space c).M → ℝ := fun b z =>
      Analysis.Integration.Measure.riemannianVolumeDensity (reference c) ((limit c).metric (0 - z.1)) z.2 * ψ z.1 *
        ((limit c).metric (0 - z.1)).inner z.2
          (gradFun ((limit c).metric (0 - z.1))
            (perelmanDensity (N₀) z.1 (ℓ z.1)) z.2)
          (gradFun ((limit c).metric (0 - z.1)) (fun y => Analysis.Calculus.Cutoff.Profile.evalue
            ((b : ℝ≥0∞) * riemannianEDistOf (reference c) (space c).basepoint y)) z.2);
    (∀ b, Integrable (f b)
      (μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (reference c)))) ∧
      ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
        (a : ι → NNReal), Tendsto a l (𝓝 0) →
          Tendsto (fun i => ∫ z, |f (a i) z|
            ∂(μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (reference c)))) l (𝓝 0) := by
  intro f
  let : ConnectedSpace (space c).M := c.targetConn
  let : SecondCountableTopology (space c).M := ChartedSpace.secondCountable_of_sigmaCompact E₀ _
  let g := reference c
  let h : W₀ → SmoothRiemannianMetric (𝓡 n) (space c).M := fun theta => (limit c).metric (0 - theta)
  let ρ : W₀ × (space c).M → ℝ := fun z => Analysis.Integration.Measure.riemannianVolumeDensity g (h z.1) z.2
  let u : W₀ → (space c).M → ℝ := fun theta =>
    perelmanDensity (N₀) theta (ℓ theta)
  have hm : Integrable (fun z => ρ z * u z.1 z.2)
      (μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) g)) :=
    integrable_density c p hl hmass μ g
  have hw : Integrable (fun z => |ψ z.1| * (ρ z * u z.1 z.2))
      (μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) g)) :=
    hm.bdd_mul (c := ‖ψ‖) (ψ.continuous.comp continuous_fst).abs.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs, abs_abs] using ψ.norm_coe_le_norm z.1)
  have hu0 (theta : W₀) (x : (space c).M) : 0 ≤ u theta x :=
    (mul_pos (prefactor_pos _ (ratio_pos theta)) (Real.exp_pos _)).le
  have hρ0 (z : W₀ × (space c).M) : 0 ≤ ρ z := (Analysis.Integration.Measure.riemannianVolumeDensity_pos _ _ _).le
  have hgh (theta : W₀) := reference_le c theta.property
  obtain ⟨C,hC⟩ := density_gradient c p hl
  have hp : Continuous (fun z : W₀ × (space c).M => (0 - (z.1 : ℝ),z.2)) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
  have hρc0 := (Analysis.Integration.Measure.riemannianVolumeDensity_family_continuousOn
    g (limit c).metric (full c).solution.smoothMetric.chartGramMatrix_continuousOn_carrier).comp_continuous hp
    (fun z => ⟨show 0 - (z.1 : ℝ) < 0 from sub_neg.mpr (ratio_pos z.1), mem_univ _⟩)
  have hρc : Continuous ρ := hρc0
  have huc : Continuous u.uncurry := by
    unfold u perelmanDensity perelmanDensityPrefactor Function.uncurry
    apply Continuous.mul
    · apply Continuous.rpow_const
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
      intro z
      exact Or.inl (mul_ne_zero (mul_ne_zero (show (4:ℝ) ≠ 0 by norm_num) Real.pi_ne_zero)
        (ne_of_gt (ratio_pos z.1)))
    · exact Real.continuous_exp.comp (density_potential_cont c p hl).neg
  have hhc := (full c).solution.smoothMetric.metricCLMSection_continuousOn_carrier.comp_continuous hp
    (fun z => ⟨show 0 - (z.1 : ℝ) < 0 from sub_neg.mpr (ratio_pos z.1), mem_univ _⟩)
  have hw' : Integrable (fun z => |ρ z * ψ z.1| * u z.1 z.2)
      (μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) g)) := by
    apply hw.congr
    filter_upwards [] with z
    rw [abs_mul, abs_of_nonneg (hρ0 z)]
    ring
  have hv := (hρc.mul (ψ.continuous.comp continuous_fst)).measurable
  constructor
  · intro b
    exact Analysis.integrable_mul_inner_grad_distance_cutoff
      (μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) g)) b g h hhc
      (Eventually.of_forall fun z => hgh z.1) huc (Eventually.of_forall fun z => hu0 z.1 z.2)
      hv hw' (space c).basepoint C (Eventually.of_forall fun z => hC z.1 z.1.property z.2)
  · intro ι l _ a ha
    exact Analysis.tendsto_integral_abs_mul_inner_grad_distance_cutoff
      (μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) g)) a ha g h hhc
      (Eventually.of_forall fun z => hgh z.1) huc (Eventually.of_forall fun z => hu0 z.1 z.2)
      hv hw' (space c).basepoint C (Eventually.of_forall fun z => hC z.1 z.1.property z.2)

theorem cutoff_flux (hl : WindowLimit c p σ ℓ) (hmass : WindowMass c p ℓ)
    (μ : MeasureTheory.Measure (W₀)) [IsFiniteMeasure μ]
    (ψ : C(W₀, ℝ))
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    (a : ι → ℝ≥0) (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun i => ∫ theta : W₀, ψ theta *
      ∫ x : (space c).M, ((limit c).metric (0 - theta)).inner x
        (gradFun ((limit c).metric (0 - theta))
          (perelmanDensity (N₀) theta (ℓ theta)) x)
        (gradFun ((limit c).metric (0 - theta)) (fun y => Analysis.Calculus.Cutoff.Profile.evalue
          ((a i : ℝ≥0∞) * riemannianEDistOf (reference c) (space c).basepoint y)) x)
        ∂riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) ((limit c).metric (0 - theta)) ∂μ)
      l (𝓝 0) := by
  let g : W₀ → SmoothRiemannianMetric (𝓡 n) (space c).M := fun theta => (limit c).metric (0 - theta)
  let V : ι → W₀ × (space c).M → ℝ := fun i z =>
    (g z.1).inner z.2
      (gradFun (g z.1) (perelmanDensity (N₀) z.1 (ℓ z.1)) z.2)
      (gradFun (g z.1) (fun y => Analysis.Calculus.Cutoff.Profile.evalue
        ((a i : ℝ≥0∞) * riemannianEDistOf (reference c) (space c).basepoint y)) z.2)
  let w : ι → W₀ × (space c).M → ℝ := fun i z =>
    Analysis.Integration.Measure.riemannianVolumeDensity (reference c) (g z.1) z.2 * ψ z.1 * V i z
  have hi (i : ι) : Integrable (w i)
      (μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (reference c))) :=
    (flux_control c p hl hmass μ ψ).1 (a i)
  have habs : Tendsto (fun i => ∫ z, |w i z|
      ∂μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (reference c))) l (𝓝 0) :=
    (flux_control c p hl hmass μ ψ).2 a ha
  have hlimw : Tendsto (fun i => ∫ z, w i z
      ∂μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (reference c))) l (𝓝 0) := by
    apply squeeze_zero_norm (fun i => ?_) habs
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (w i)
  have heq (i : ι) : (∫ z, w i z
      ∂μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (reference c))) =
      ∫ theta, ψ theta * ∫ x, V i (theta, x)
        ∂riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g theta) ∂μ := by
    have hf : Integrable (fun z : W₀ × (space c).M =>
        Analysis.Integration.Measure.riemannianVolumeDensity (reference c) (g z.1) z.2 • (ψ z.1 * V i z))
        (μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (reference c))) := by
      convert hi i using 1
      funext z
      simp only [w, smul_eq_mul, mul_assoc]
    calc
      _ = ∫ z, Analysis.Integration.Measure.riemannianVolumeDensity (reference c) (g z.1) z.2 • (ψ z.1 * V i z)
          ∂μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (reference c)) := by
        apply integral_congr_ae
        filter_upwards [] with z
        simp only [w, smul_eq_mul, mul_assoc]
      _ = ∫ theta, ∫ x, ψ theta * V i (theta, x)
          ∂riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g theta) ∂μ :=
        Analysis.Integration.Measure.integral_prod_volumeDensity_smul μ (reference c) g (fun z => ψ z.1 * V i z) hf
      _ = _ := by simp only [integral_const_mul]
  simp_rw [heq] at hlimw
  exact hlimw

theorem flux_slice (hl : WindowLimit c p σ ℓ) (hmass : WindowMass c p ℓ)
    (a : ℝ≥0) (theta : W₀) :
    Integrable (fun x : (space c).M => ((limit c).metric (0 - theta)).inner x
      (gradFun ((limit c).metric (0 - theta))
        (perelmanDensity (N₀) theta (ℓ theta)) x)
      (gradFun ((limit c).metric (0 - theta)) (fun y => Analysis.Calculus.Cutoff.Profile.evalue
        ((a : ℝ≥0∞) * riemannianEDistOf (reference c) (space c).basepoint y)) x))
      (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) ((limit c).metric (0 - theta))) := by
  let _ := Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_sigmaFinite (reference c)
  let ψ : C(W₀, ℝ) := ⟨fun _ => 1, continuous_const⟩
  have hi := (flux_control c p hl hmass (Measure.dirac theta) ψ).1 a
  simp only [ψ, ContinuousMap.coe_mk, mul_one] at hi
  have hi' := hi.prod_right_ae
  rw [ae_dirac_eq] at hi'
  apply (Analysis.Integration.Measure.integrable_riemannianVolumeMeasure_iff (reference c)
    ((limit c).metric (0 - theta)) _).mpr
  exact hi'

end RealBackward
end AncientKRF
end

/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/BackwardFlowDensityFlux.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for the real case use the closed ancient Ricci flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/

/-! # The mass of an expanding cutoff in the fixed reference metric -/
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


theorem cutoff_mass (hl : WindowLimit c p σ ℓ) (hmass : WindowMass c p ℓ)
    (μ : MeasureTheory.Measure (W₀)) [IsFiniteMeasure μ]
    (R : SmoothRiemannianMetric (𝓡 n) (space c).M)
    (ψ : C(W₀, ℝ))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (a : ι → NNReal) (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun i => ∫ z : W₀ × (space c).M,
      Analysis.Calculus.Cutoff.Profile.evalue
        ((a i : ℝ≥0∞) * riemannianEDistOf (reference c) (space c).basepoint z.2) *
      (ψ z.1 * (Analysis.Integration.Measure.riemannianVolumeDensity R ((limit c).metric (0 - z.1)) z.2 *
        perelmanDensity (N₀) z.1 (ℓ z.1) z.2))
      ∂μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R)) l
      (𝓝 ((∫ theta, ψ theta ∂μ) * (asymptoticReducedVolume F.S 0 p).toReal)) := by
  let : ConnectedSpace (space c).M := c.targetConn
  let _ := riemannianVolumeMeasure_sigmaFinite R
  let g : W₀ → SmoothRiemannianMetric (𝓡 n) (space c).M := fun theta => (limit c).metric (0 - theta)
  let ρ : W₀ × (space c).M → ℝ := fun z => Analysis.Integration.Measure.riemannianVolumeDensity R (g z.1) z.2
  let u : W₀ → (space c).M → ℝ := fun theta =>
    perelmanDensity (N₀) theta (ℓ theta)
  have hm : Integrable (fun z => ρ z * u z.1 z.2)
      (μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R)) :=
    integrable_density c p hl hmass μ R
  have hw : Integrable (fun z => ψ z.1 * (ρ z * u z.1 z.2))
      (μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R)) :=
    hm.bdd_mul (c := ‖ψ‖) (ψ.continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => ψ.norm_coe_le_norm z.1)
  have hmass (theta : W₀) :
      (∫ x, ρ (theta, x) * u theta x
        ∂riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R) =
        (asymptoticReducedVolume F.S 0 p).toReal := by
    have he := Analysis.Integration.Measure.integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul R (g theta) (u theta)
    change (∫ x, u theta x ∂riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g theta)) =
      (∫ x, ρ (theta, x) * u theta x ∂riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R) at he
    rw [← he]
    have hu : Continuous (u theta) := by
      unfold u perelmanDensity
      exact continuous_const.mul (Real.continuous_exp.comp
        ((density_potential_cont c p hl).comp (continuous_const.prodMk continuous_id)).neg)
    have hu0 (x : (space c).M) : 0 ≤ u theta x :=
      (mul_pos (prefactor_pos _ (ratio_pos theta)) (Real.exp_pos _)).le
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hu0) hu.aestronglyMeasurable]
    exact congrArg ENNReal.toReal (density_total c p hmass theta)
  have htotal : (∫ z, ψ z.1 * (ρ z * u z.1 z.2)
      ∂μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R)) =
      (∫ theta, ψ theta ∂μ) * (asymptoticReducedVolume F.S 0 p).toReal := by
    rw [integral_prod _ hw]
    simp_rw [integral_const_mul, hmass]
    exact integral_mul_const _ _
  have h := Analysis.Integration.Integral.tendsto_integral_evalue_smul
    ((DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist (reference c) (space c).basepoint).comp continuous_snd).aemeasurable
    (Eventually.of_forall fun z => riemannianEDistOf_ne_top (reference c) (space c).basepoint z.2)
    hw a ha
  rw [htotal] at h
  exact h

end RealBackward
end AncientKRF
end

/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/BackwardFlowRigidity.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for the real case use the closed ancient Ricci flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/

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

end RealBackward
end AncientKRF
end
