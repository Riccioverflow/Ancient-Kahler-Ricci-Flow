import FullKRF.RealTests
import DifferentialGeometry.Analysis.Parabolic.MetricDivergenceChart
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Viscosity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.WeakEquation
import DifferentialGeometry.Geometry.Metric.Family.TimeComposition

/-! # Weak conjugate heat equation and regularity criterion
Adapted from H03-continue KRFShrinker.{AtOne,Subsolution,Weak}.
-/

/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/BackwardFlowRigidity.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for the real case use the closed ancient Ricci flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/

/-! # Reduction to the classical heat equation alone -/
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

/-- Positive heat density gives smoothness for the original potential. -/
theorem smooth_of_heat {ℓ : ℝ → (space c).M → ℝ} (hu : Heat c ℓ) :
    ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓡 n)) 𝓘(ℝ,ℝ) ∞ (Function.uncurry ℓ)
      (Ioo (1/2 : ℝ) 2 ×ˢ univ) := by
  let u := fun r => perelmanDensity N₀ r (ℓ r)
  have ht (w : ℝ × (space c).M) (hw : w ∈ Ioo (1/2 : ℝ) 2 ×ˢ univ) : 0 < w.1 :=
    lt_trans (by norm_num : (0 : ℝ) < 1/2) hw.1.1
  have h := contMDiffOn_perelmanPotential N₀ (u := u) hu.jointSmooth ht
    (fun w hw => mul_pos (prefactor_pos _ (ht w hw)) (Real.exp_pos _))
  apply h.congr
  intro w hw
  exact (congrFun (potential_density N₀ (ht w hw) (ℓ w.1)) w.2).symm

variable [ConnectedSpace M]

/-- For any smooth limit the two viscosity tests coincide. -/
theorem hj_of_smooth (p : M) {σ : ℕ → ℕ} {f : ℝ → (space c).M → ℝ}
    (hl : WindowLimit c p σ f)
    (hs : ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓡 n)) 𝓘(ℝ,ℝ) ∞ (Function.uncurry f)
      (Ioo (1/2 : ℝ) 2 ×ˢ univ)) : HJ c f := by
  intro t ht x
  let U := fun w : ℝ × E₀ => f w.1 ((extChartAt (𝓡 n) x).symm w.2)
  let z := extChartAt (𝓡 n) x x
  have hz : z ∈ (extChartAt (𝓡 n) x).target := mem_extChartAt_target (I := 𝓡 n) x
  have hi : z ∈ interior (extChartAt (𝓡 n) x).target :=
    (isOpen_extChartAt_target (I := 𝓡 n) x).interior_eq.symm ▸ hz
  have hu : ContDiffAt ℝ 1 U (t,z) := by
    have he : ContMDiffAt 𝓘(ℝ,E₀) (𝓡 n) 1 (extChartAt (𝓡 n) x).symm z :=
      ((contMDiffOn_extChartAt_symm x).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds hz))
    have hm : ContMDiffAt 𝓘(ℝ,ℝ × E₀) (𝓘(ℝ,ℝ).prod (𝓡 n)) 1
        (fun w : ℝ × E₀ => (w.1,(extChartAt (𝓡 n) x).symm w.2)) (t,z) :=
      contDiffAt_fst.contMDiffAt.prodMk (he.comp (t,z) contDiffAt_snd.contMDiffAt)
    have hh := (hs.contMDiffAt (x := (t,(extChartAt (𝓡 n) x).symm z))
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,mem_univ _⟩)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    exact (hh.comp (t,z) hm).contDiffAt
  have htests := (limit_tests c p hl x (z := (t,z)) ⟨ht,hz⟩).1 U hu
  have hchart : chartHamiltonian c f x U (t,z) = 0 := by
    apply le_antisymm (htests.1 _) (htests.2 _)
    · change IsLocalMax (fun w => U w - U w) (t,z)
      simp only [sub_self]
      exact isLocalMax_const
    · change IsLocalMin (fun w => U w - U w) (t,z)
      simp only [sub_self]
      exact isLocalMin_const
  have hU := hu.differentiableAt (by norm_num)
  have htime : deriv (fun r => f r x) t = fderiv ℝ U (t, z) (1, 0) := by
    have h := hU.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
    simpa only [Function.comp_def, id_eq, U, z, extChartAt_to_inv] using h.deriv
  have hpartial (j : Fin (Module.finrank ℝ (E₀))) :
      partialDeriv j (scalarOnE (I := 𝓡 n) x (f t)) z =
        fderiv ℝ U (t, z) (0, chartModelBasis (E₀) j) := by
    have h := Analysis.fderiv_const_prod hU
    change fderiv ℝ (fun y => f t ((extChartAt (𝓡 n) x).symm y)) z _ = _
    simpa only [U, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
      congrArg (fun A : E₀ →L[ℝ] ℝ => A (chartModelBasis (E₀) j)) h
  have hgrad := normGradSqFun_eq_chartInvGram_sum ((limit c).metric (-t)) x (f := f t)
    (show x ∈ (trivializationAt (E₀) (TangentSpace (𝓡 n)) x).baseSet from
      by
        rw [trivializationAt_baseSet_eq_chartAt_source]
        exact mem_chart_source E₀ x) hi
  dsimp only [z] at hpartial
  simp_rw [hpartial] at hgrad
  change fderiv ℝ U (t, z) (1, 0) + (1 / 2 : ℝ) *
    ∑ k, ∑ j, chartInvGramOnE ((limit c).metric (-t)) x k j z *
      fderiv ℝ U (t, z) (0, chartModelBasis (E₀) j) *
      fderiv ℝ U (t, z) (0, chartModelBasis (E₀) k) -
    (1 / 2 : ℝ) * metricScalarAt ((limit c).metric (-t)) ((extChartAt (𝓡 n) x).symm z) +
    U (t, z) / (2 * t) = 0 at hchart
  simp only [chartInvGramOnE_def, U, z, extChartAt_to_inv] at hchart
  change 2 * deriv (fun r => f r x) t + normGradSqFun ((limit c).metric (-t)) (f t) x -
    metricScalarAt ((limit c).metric (-t)) x + f t x / t = 0
  rw [htime, hgrad]
  have hdiv : f t x / (2 * t) = f t x / t / 2 := by ring
  rw [hdiv] at hchart
  linarith

/-- There is no separate Hamilton–Jacobi hypothesis in this reduction. -/
theorem hj_of_heat (p : M) {σ : ℕ → ℕ} {ℓ : ℝ → (space c).M → ℝ}
    (hl : WindowLimit c p σ ℓ) (hu : Heat c ℓ) : HJ c ℓ :=
  hj_of_smooth c p hl (smooth_of_heat c hu)

theorem shrinker_at_one_of_heat (p : M) {σ : ℕ → ℕ} {ℓ : ℝ → (space c).M → ℝ}
    (hl : WindowLimit c p σ ℓ) {f : (space c).M → ℝ} (he : ℓ 1 = f) (hu : Heat c ℓ) :
    ∃ h : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ f,
      gradientRicciSoliton (space c).metric ⟨f,h⟩ 1 ∧
      hamiltonNormalized (space c).metric ⟨f,h⟩ 1 :=
  shrinker_at_one_of_heat_hj c ℓ f he hu (hj_of_heat c p hl hu)

end RealBackward
end AncientKRF
end

/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/BackwardFlowHeatTest.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for the real case use the closed ancient Ricci flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/

/-! # The limiting Perelman density is a viscosity subsolution -/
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

def chartWeight (ℓ : ℝ → (space c).M → ℝ) (a : (space c).M) (z : ℝ × E₀) : ℝ :=
  perelmanDensity N₀ z.1 (ℓ z.1) ((extChartAt (𝓡 n) a).symm z.2)

variable [ConnectedSpace M] (p : M) {σ : ℕ → ℕ} {ℓ : ℝ → (space c).M → ℝ}

/-- Combine the two lower tests before exponentiating. -/
theorem limit_heat_test (hl : WindowLimit c p σ ℓ)
    (a : (space c).M) {z : ℝ × E₀}
    (hz : z ∈ Ioo (1/2 : ℝ) 2 ×ˢ (extChartAt (𝓡 n) a).target)
    (φ : ℝ × E₀ → ℝ) (hφ : ContDiffAt ℝ 2 φ z)
    (hm : IsLocalMin (fun w => chartLength c ℓ a w - φ w) z) :
    0 ≤ fderiv ℝ φ z (1,0) - chartLaplacian c a φ z + chartGradientSq c a φ z -
      chartScalar c a z + (N₀ : ℝ)/(2*z.1) := by
  obtain ⟨hj,ht⟩ := limit_tests c p hl a hz
  have h1 := (hj φ (hφ.of_le (by norm_num))).2 hm
  have h2 := ht φ hφ hm
  unfold chartHamiltonian at h1
  have he : ((N₀ : ℝ)/2 - chartLength c ℓ a z) / z.1 +
      2 * (chartLength c ℓ a z / (2 * z.1)) = (N₀ : ℝ) / (2 * z.1) := by ring
  linarith only [he,h1,h2]

/-- The upper-test convention has backward heat operator ∂τ − Δ + R. -/
theorem density_upper_test (hl : WindowLimit c p σ ℓ)
    (a : (space c).M) {z : ℝ × E₀}
    (hz : z ∈ Ioo (1/2 : ℝ) 2 ×ˢ (extChartAt (𝓡 n) a).target)
    (φ : ℝ × E₀ → ℝ) (hφ : ContDiffAt ℝ 2 φ z)
    (hm : IsLocalMax (fun w => chartWeight c ℓ a w - φ w) z) :
    fderiv ℝ φ z (1,0) - chartLaplacian c a φ z +
      chartScalar c a z * chartWeight c ℓ a z ≤ 0 := by
  let f := chartLength c ℓ a
  let A := fun i j => chartInvGramOnE (I := 𝓡 n) ((limit c).metric (-z.1)) a i j z.2
  let B := fun i j k => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := 𝓡 n) ((limit c).metric (-z.1)) a i j k z.2
  let d : E₀ := ∑ i : Fin N₀, ∑ j : Fin N₀, ∑ k : Fin N₀, (A i j * B i j k) • chartModelBasis E₀ k
  have htime : 0 < z.1 := lt_trans (by norm_num : (0:ℝ) < 1/2) hz.1.1
  have hD (P : (ℝ × E₀) →L[ℝ] ℝ) : P (1, d) = P (1, 0) +
      ∑ i : Fin N₀, ∑ j : Fin N₀, A i j * ∑ k : Fin N₀, B i j k * P (0, chartModelBasis E₀ k) := by
    have heq : ((1 : ℝ), d) = (1, (0 : E₀)) + (0, d) := by ext <;> simp
    rw [heq, map_add]
    change P (1, 0) + P ((ContinuousLinearMap.inr ℝ ℝ E₀) d) = _
    simp only [d, map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.inr_apply, Finset.mul_sum, mul_assoc]
  have hop (P : (ℝ × E₀) →L[ℝ] ℝ) (C : (ℝ × E₀) →L[ℝ] (ℝ × E₀) →L[ℝ] ℝ) :
      P (1, d) - (∑ i : Fin N₀, ∑ j : Fin N₀, A i j * C (0, chartModelBasis E₀ i) (0, chartModelBasis E₀ j)) =
        P (1, 0) - ∑ i : Fin N₀, ∑ j : Fin N₀, A i j *
          (C (0, chartModelBasis E₀ i) (0, chartModelBasis E₀ j) -
            ∑ k : Fin N₀, B i j k * P (0, chartModelBasis E₀ k)) := by
    rw [hD]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hquad (P : (ℝ × E₀) →L[ℝ] ℝ) :
      (∑ i : Fin N₀, ∑ j : Fin N₀, A i j * P (0, chartModelBasis E₀ i) * P (0, chartModelBasis E₀ j)) =
        ∑ i : Fin N₀, ∑ j : Fin N₀, A i j * P (0, chartModelBasis E₀ j) * P (0, chartModelBasis E₀ i) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hh := perelmanDensity_upper_test_of_conjugate_heat_lower_test N₀ f htime d
    (chartModelBasis E₀) A (chartScalar c a z)
    (fun psi hpsi hmin => ?_) φ hφ hm
  · rw [hop] at hh
    exact hh
  · rw [hop,hquad]
    exact limit_heat_test c p hl a hz psi hpsi hmin

end RealBackward
end AncientKRF
end

/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/BackwardFlowRigidity.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for the real case use the closed ancient Ricci flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/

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

end RealBackward
end AncientKRF
end
