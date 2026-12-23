import KRFShrinker.DensityLip
import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.GradientIdentities

/-! # Linear spatial bound for the logarithmic derivative of the limit density -/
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
local notation "E₀" => EuclideanSpace ℝ (Fin n)
local notation "N₀" => Module.finrank ℝ E₀

variable (c : Seed B) (p : M) {σ : ℕ → ℕ} {ℓ : ℝ → (space c).M → ℝ}
  {K D r : ℝ}

theorem length_gradient (hl : WindowLimit c p σ ℓ)
    (k : Propagation.Cap F K) (hc : TimeCorrection F D)
    (hr : r ∈ Icc (1/2 : ℝ) 2) (x : (space c).M) :
    normGradSqFun ((limit c).metric (-r)) (ℓ r) x ≤
      144 * (ℓ r x + (D+K^2+1)) := by
  let : ConnectedSpace (space c).M := c.targetConn
  let g := (limit c).metric (-r)
  let Q := D+K^2+1
  let f := ℓ r + (fun _ : (space c).M => Q)
  let C : ℝ≥0 := ⟨6,by norm_num⟩
  have hf (z : (space c).M) : 0 ≤ f z := by
    have hD := hc.1
    exact add_nonneg (window_nonneg c p hl hr z) (show 0 ≤ D+K^2+1 by positivity)
  have hs (y z : (space c).M) : edist (Real.sqrt (f y)) (Real.sqrt (f z)) ≤
      (C : ℝ≥0∞) * riemannianEDistOf g y z := by
    have h := limit_sqrt_slice c p hl k hc hr y z
    have hu := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),
      ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)] at hu
    rw [edist_dist,Real.dist_eq,ENNReal.coe_nnreal_eq]
    exact hu
  have hgr := Gradient.grad_norm_sq_le_of_sqrt_lipschitz g hf hs x
  change g.inner x (gradFun g (ℓ r) x) (gradFun g (ℓ r) x) ≤ 144 * f x
  by_cases hd : MDifferentiableAt (𝓡 n) 𝓘(ℝ,ℝ) (ℓ r) x
  · have he : gradFun g f x = gradFun g (ℓ r) x := by
      unfold f
      rw [Operator.gradFun_add g hd (mdifferentiableAt_const (c := Q)),Operator.gradFun_const,add_zero]
    rw [he,show 4*(C:ℝ)^2 = 144 by change 4*(6:ℝ)^2 = 144; norm_num] at hgr
    exact hgr
  · rw [gradFun_eq_zero_of_mfderiv_eq_zero g _ (mfderiv_zero_of_not_mdifferentiableAt hd)]
    simp only [map_zero]
    exact mul_nonneg (by norm_num) (hf x)

/-- Pointwise bound matched to the distance cutoff flux theorem, including
points where the potential does not have a manifold derivative. -/
theorem density_gradient (hl : WindowLimit c p σ ℓ) :
    ∃ C : ℝ≥0, ∀ r ∈ Icc (1/2 : ℝ) 2, ∀ x : (space c).M,
      Real.sqrt (normGradSqFun ((limit c).metric (0-r)) (perelmanDensity N₀ r (ℓ r)) x) ≤
        C * (1 + (riemannianEDistOf (reference c) (space c).basepoint x).toReal) *
          perelmanDensity N₀ r (ℓ r) x := by
  obtain ⟨K,_,k⟩ := Propagation.cap_of_decay B.sol.typeI_bound
  obtain ⟨D,hc⟩ := time_correction B.sol B.sol.typeI
  obtain ⟨H,hH,hb⟩ := shifted_growth c p hl k hc
  refine ⟨⟨12*H,by positivity⟩,fun r hr x => ?_⟩
  rw [zero_sub]
  let u := perelmanDensity N₀ r (ℓ r) x
  let d := (riemannianEDistOf (reference c) (space c).basepoint x).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hu : 0 < u := mul_pos (prefactor_pos _ (by linarith only [hr.1] : 0 < r)) (Real.exp_pos _)
  have hg := length_gradient c p hl k hc hr x
  have he : normGradSqFun ((limit c).metric (-r)) (perelmanDensity N₀ r (ℓ r)) x =
      u^2 * normGradSqFun ((limit c).metric (-r)) (ℓ r) x :=
    density_grad_sq _ N₀ r (ℓ r) x
  rw [he]
  change _ ≤ 12*H*(1+d)*u
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have hb' : ℓ r x + (D+K^2+1) ≤ (H*(1+d))^2 := (Real.sqrt_le_iff.mp (hb r hr x)).2
  calc
    _ ≤ u^2 * (144 * (H*(1+d))^2) := mul_le_mul_of_nonneg_left
      (hg.trans (mul_le_mul_of_nonneg_left hb' (by norm_num))) (sq_nonneg _)
    _ = _ := by ring

end Backward
end AncientKRF
end
