/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/BackwardFlowRigidity.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for H03: use the closed ancient Kähler flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/
import KRFShrinker.AtOne
import KRFShrinker.Subsolution
import DifferentialGeometry.Analysis.Parabolic.MetricDivergenceChart
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Viscosity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.WeakEquation
import DifferentialGeometry.Geometry.Metric.Family.TimeComposition

/-! # The remaining weak formulation

The subsolution needs local Lipschitz control to use the pinned
viscosity-to-weak theorem. Equality for signed tests is a separate condition.
-/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology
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

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel

local notation "E₀" => EuclideanSpace ℝ (Fin n)
local notation "N₀" => Module.finrank ℝ E₀

variable (c : Seed B)
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open scoped Matrix.Norms.Elementwise

local instance : MeasurableSpace E₀ := borel E₀
local instance : BorelSpace E₀ := ⟨rfl⟩

def DensityLip (ℓ : ℝ → (space c).M → ℝ) : Prop :=
  ∀ a, LocallyLipschitzOn (Ioo (1/2 : ℝ) 2 ×ˢ (extChartAt (𝓡 n) a).target)
    (chartWeight c ℓ a)

def timePair (ℓ : ℝ → (space c).M → ℝ) (a : (space c).M) (φ : ℝ × E₀ → ℝ) :=
  ∫ z, chartDensityOnE ((limit c).metric (0-z.1)) a z.2 * chartWeight c ℓ a z *
    fderiv ℝ φ z (1,0) ∂volume.prod (modelHaar (E := E₀))

def spacePair (ℓ : ℝ → (space c).M → ℝ) (a : (space c).M) (φ : ℝ × E₀ → ℝ) :=
  ∑ i : Fin N₀, ∑ j : Fin N₀, ∫ z,
    (chartInvGramOnE ((limit c).metric (0-z.1)) a i j z.2 *
      chartDensityOnE ((limit c).metric (0-z.1)) a z.2) *
    lineDeriv ℝ (chartWeight c ℓ a) z (0, chartModelBasis E₀ j) *
    fderiv ℝ φ z (0, chartModelBasis E₀ i) ∂volume.prod (modelHaar (E := E₀))

def WeakHeat (ℓ : ℝ → (space c).M → ℝ) : Prop :=
  ∀ a : (space c).M, ∀ φ : ℝ × E₀ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ → tsupport φ ⊆ Ioo (1/2 : ℝ) 2 ×ˢ (extChartAt (𝓡 n) a).target →
    timePair c ℓ a φ = spacePair c ℓ a φ

variable {ℓ : ℝ → (space c).M → ℝ}

/-- Only the chart Lipschitz estimate is needed for this direction. -/
theorem weak_le_of_lip [ConnectedSpace M] (p : M) {σ : ℕ → ℕ}
    (hl : WindowLimit c p σ ℓ) (hlip : DensityLip c ℓ)
    (a : (space c).M) {φ : ℝ × E₀ → ℝ}
    (hφ : LocallyLipschitzOn (Ioo (1/2 : ℝ) 2 ×ˢ (extChartAt (𝓡 n) a).target) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo (1/2 : ℝ) 2 ×ˢ (extChartAt (𝓡 n) a).target)
    (hφ0 : ∀ x, 0 ≤ φ x) : spacePair c ℓ a φ ≤ timePair c ℓ a φ := by
  have hd : Ioo (1/2 : ℝ) 2 ×ˢ interior (extChartAt (𝓡 n) a).target ⊆
      Ioo (1/2 : ℝ) 2 ×ˢ (extChartAt (𝓡 n) a).target := Set.prod_mono Subset.rfl interior_subset
  have hs : tsupport φ ⊆ Ioo (1/2 : ℝ) 2 ×ˢ interior (extChartAt (𝓡 n) a).target := by
    rw [(isOpen_extChartAt_target (I := 𝓡 n) a).interior_eq]
    exact hφs
  have hreg : ∀ t ∈ Ioo (1/2 : ℝ) 2, 0-t < 0 :=
    fun _ ht => sub_neg.mpr (lt_trans (by norm_num : (0 : ℝ) < 1/2) ht.1)
  refine conjugate_heat_weak_le_in_chart_of_upper_tests (limit c) (full c).solution 0
    isOpen_Ioo hreg a ((hlip a).mono hd) ?_ (volume.prod (modelHaar (E := E₀)))
      (hφ.mono hd) hφc hs hφ0
  intro z hz ψ hψ hm
  rw [zero_sub]
  exact density_upper_test c p hl a (hd hz) ψ hψ hm

theorem smooth_density_of_weak (hlip : DensityLip c ℓ) (hw : WeakHeat c ℓ) :
    ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞
      (fun w : ℝ × (space c).M => perelmanDensity N₀ w.1 (ℓ w.1) w.2)
      (Ioo (1/2 : ℝ) 2 ×ˢ univ) := by
  have hp {t : ℝ} (ht : t ∈ Ioo (1/2 : ℝ) 2) : 0 < t :=
    lt_trans (by norm_num : (0:ℝ) < 1/2) ht.1
  have hG : MetricFamilySmoothOn slab (fun t => (limit c).metric (0-t)) :=
    (full c).solution.smoothMetric.comp_time (f := fun t => 0-t) (D' := slab)
      (contDiff_const.sub contDiff_id).contDiffOn (continuous_const.sub continuous_id).continuousOn
      (fun t ht => show 0 - t < 0 from sub_neg.mpr (hp ht))
      (fun t ht => show 0 - t < 0 from sub_neg.mpr (hp ht))
  have hchart (a : (space c).M) : ContDiffOn ℝ (⊤ : ℕ∞) (chartWeight c ℓ a)
      (Ioo (1/2 : ℝ) 2 ×ˢ (extChartAt (𝓡 n) a).target) := by
    apply contDiffOn_of_chart_weak_equation hG (a := 1/2) (b := 2) Subset.rfl a
      (isOpen_extChartAt_target (I := 𝓡 n) a)
      (by rw [(isOpen_extChartAt_target (I := 𝓡 n) a).interior_eq]) (hlip a)
    exact hw a
  intro w hw'
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_source, ModelWithCorners.Boundaryless.range_eq_univ,
    contMDiffWithinAt_univ]
  have hz : (w.1, extChartAt (𝓡 n) w.2 w.2) ∈ Ioo (1/2 : ℝ) 2 ×ˢ (extChartAt (𝓡 n) w.2).target :=
    ⟨hw'.1, mem_extChartAt_target (I := 𝓡 n) w.2⟩
  have hh := ((hchart w.2).contDiffAt
    ((isOpen_Ioo.prod (isOpen_extChartAt_target (I := 𝓡 n) w.2)).mem_nhds hz)).contMDiffAt
  unfold chartWeight at hh
  simpa only [Function.comp_def, extChartAt_prod, PartialEquiv.prod_coe_symm,
    extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    extChartAt_coe_symm, Function.id_def, PartialEquiv.prod_coe] using hh

theorem heat_of_weak (hlip : DensityLip c ℓ) (hw : WeakHeat c ℓ) : Heat c ℓ := by
  have hu := smooth_density_of_weak c hlip hw
  refine ⟨hu,hu.continuousOn,?_,?_⟩
  · intro t ht
    have h := hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (s := (univ : Set (space c).M)) (fun y _ => ⟨ht,mem_univ y⟩)
    exact contMDiffOn_univ.mp h
  · intro t ht x
    have hreg : ∀ t ∈ Ioo (1/2 : ℝ) 2, 0-t < 0 :=
      fun _ h => sub_neg.mpr (lt_trans (by norm_num : (0:ℝ) < 1/2) h.1)
    have he := hasDerivAt_of_conjugate_heat_weak_equation (limit c) (full c).solution 0
      isOpen_Ioo hreg (u := fun r => perelmanDensity N₀ r (ℓ r)) hu hw ht x
    simpa only [neg_mul,sub_eq_add_neg] using he

theorem shrinker_at_one_of_weak [ConnectedSpace M] (p : M) {σ : ℕ → ℕ}
    (hl : WindowLimit c p σ ℓ) {f : (space c).M → ℝ} (he : ℓ 1 = f)
    (hlip : DensityLip c ℓ) (hw : WeakHeat c ℓ) :
    ∃ h : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f,
      gradientRicciSoliton (space c).metric ⟨f,h⟩ 1 ∧
      hamiltonNormalized (space c).metric ⟨f,h⟩ 1 :=
  shrinker_at_one_of_heat c p hl he (heat_of_weak c hlip hw)

end Backward
end AncientKRF
end
