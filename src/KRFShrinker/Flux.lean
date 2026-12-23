/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/BackwardFlowDensityFlux and BackwardFlowRigidity.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for H03: use the closed ancient Kähler flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/
import KRFShrinker.Product
import DifferentialGeometry.Analysis.Integration.Integral.GradientCutoff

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
namespace Backward
open scoped Eternal
set_option maxHeartbeats 850000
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

end Backward
end AncientKRF
end
