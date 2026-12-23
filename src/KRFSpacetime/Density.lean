import KRFSpacetime.Mass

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

/-- One strictly positive lower bound suffices for all slices. -/
theorem window_gap [ConnectedSpace M] (p : M) {a : ℝ} (ha : a ≤ 0)
    {z : M} (hz : metricRm04At (F.S.metric a) z ≠ 0)
    {σ : ℕ → ℕ} {ℓ : ℝ → (space c).M → ℝ} (hl : WindowLimit c p σ ℓ) :
    ∃ η > (0 : ℝ), ∀ τ ∈ Icc (1/2 : ℝ) 2, ∀ x, η ≤ ℓ τ x := by
  obtain ⟨η,hη,_,_,hgap⟩ := terminal_gap_fixed B.sol ha hz
  refine ⟨η,hη,?_⟩
  intro τ hτ x
  apply ge_of_tendsto (window_pointwise c p hl hτ x)
  have ht := ((full c).scales.comp hl.1.tendsto_atTop).atTop_mul_const
    (show 0 < τ by linarith only [hτ.1])
  filter_upwards [ht.eventually (hgap 0 le_rfl p)] with i hi
  exact (le_max_left _ _).trans (hi.2 (compare c (σ i) x))

end Backward
end AncientKRF
end
