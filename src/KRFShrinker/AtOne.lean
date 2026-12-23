/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/BackwardFlowRigidity.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for H03: use the closed ancient Kähler flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/
import KRFShrinker.Limit
import KRFShrinker.Reduction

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

end Backward
end AncientKRF
end
