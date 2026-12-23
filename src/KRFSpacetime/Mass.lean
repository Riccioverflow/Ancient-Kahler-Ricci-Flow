import KRFSpacetime.Reslice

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
  let fs : ℕ → M → ℝ≥0∞ := fun i => weight F 0 p (T i)
  have hm (i : ℕ) : Measurable (fs i) := weight_measurable B.sol le_rfl (ht i) p
  have hc : Tendsto (fun i => ∫⁻ y, fs (σ i) y
      ∂riemannianVolumeMeasure (𝓡 n) M (slice F 0 (ht (σ i))))
      atTop (𝓝 (asymptoticReducedVolume F.S 0 p)) := by
    apply ((volume_limit B.sol le_rfl p).comp hlarge).congr'
    exact Eventually.of_forall fun i => (weight_total F 0 p (ht (σ i))).symm
  have hlim (x : P.M) : Tendsto (fun i => fs (σ i) (Φ.map i x))
      atTop (𝓝 (ENNReal.ofReal (perelmanDensity N 1 f x))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := A)).mul (Real.continuous_exp.continuousAt.tendsto.comp (hf x).neg))
  obtain ⟨C,hC⟩ := ratio_convergence c hτ hσ
  rw [KappaSolutions.normalizedShrinkerMass_eq_lintegral_perelmanDensity_one]
  apply Φ.lintegral_eq_of_tendsto_of_tightness C hC (ratio_complete c hτ) fs hm
    (fun _ _ => ⟨ENNReal.ofReal A,ENNReal.ofReal_ne_top,Eventually.of_forall
      (fun i x _ => weight_bounded B.sol le_rfl (ht (σ i)) p (Φ.map i x))⟩)
    hlim hc
  intro ε hε
  obtain ⟨K,hk,k⟩ := Propagation.cap_of_decay B.sol.typeI_bound
  have hn : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hdim
  obtain ⟨R,hR⟩ := tight B.sol k hk hn hε
  refine ⟨R,Eventually.of_forall fun i => ?_⟩
  change (∫⁻ y in (riemannianBallOf (slice F 0 (ht (σ i))) (B.p (index c (σ i))) R)ᶜ,
    weight F 0 p (T (σ i)) y
    ∂riemannianVolumeMeasure (𝓡 n) M (slice F 0 (ht (σ i)))) ≤ ε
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

end Backward
end AncientKRF
end
