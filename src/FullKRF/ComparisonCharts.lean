import FullKRF.RealChartScale
import FullKRF.PointedBalls

/-! # The inner chart maps inside the outer chart at the second center -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u v
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {P : RealPresentation G} {Q : RealPresentation H}
    {x : M} {y : N} {p : P.V} {q : Q.V} {ε r s : ℝ}
    {C : PointedComparison G x H y ε}


/-- The conditions needed to lift a comparison and its inverse. -/
structure ChartWindow (C : PointedComparison G x H y ε) (S : Set M) (T : Set N) : Prop where
  source : S ⊆ (C.U : Set M)
  target : T ⊆ (C.V : Set N)
  maps : ∀ z : C.U, z.val ∈ S → (C.φ z).val ∈ T

attribute [local instance] RealPresentation.finite

omit [T2Space M] [T2Space N] in
theorem RealPresentation.chart_mono (P : RealPresentation G) (p : P.V)
    (hrs : r ≤ s) : P.chart p r ⊆ P.chart p s :=
  Set.preimage_mono (Metric.ball_subset_ball hrs)

theorem comparison_charts (he : ∀ z : C.U, C.errorSq z ≤ ε^2)
    (hε : (n:ℝ) * ε ≤ 1/2) (hd : 2 ≤ n)
    (hr : (n:ℝ)^10 ≤ r) (hrs : r ≤ s) (hs : 300*s ≤ ε⁻¹ - ε)
    (hx : x ∈ P.chart p r) (hy : y ∈ Q.chart q s) :
    ChartWindow C (P.chart p r) (Q.chart q (100*s)) := by
  have hp : 0 ≤ r := (by positivity : 0 ≤ (n:ℝ)^10).trans hr
  have h₁ : 3*r ≤ ε⁻¹ - ε := by linarith
  have h₂ : 3*(100*s) ≤ ε⁻¹ - ε := by linarith
  have h₃ : 2*(3*r) ≤ 99*s := by linarith
  have h₄ : s ≤ 100*s := by linarith
  have hU := P.chart_small hr hd hx
  have hV := Q.chart_small (hr.trans (hrs.trans h₄)) hd (Q.chart_mono q h₄ hy)
  refine ⟨?_,?_,?_⟩
  · intro w hw
    exact C.source_inner (lt_of_lt_of_le (hU hw) (ENNReal.ofReal_le_ofReal h₁))
  · intro w hw
    exact C.target_inner (lt_of_lt_of_le (hV hw) (ENNReal.ofReal_le_ofReal h₂))
  intro z hz
  apply Q.chart_large hy
  have hf := C.forward_ball he (by rwa [finrank_euclideanSpace_fin]) h₁ z (hU hz)
  exact lt_of_lt_of_le hf (ENNReal.ofReal_le_ofReal h₃)

/-- A single ε threshold suffices for every choice of centers and radii
at the scale of Remark 2.8. -/
def chartTolerance (n : ℕ) (κ : ℝ) :=
  (300*((chartScale n κ)⁻¹ * (n:ℝ)^10) + 2*n + 1)⁻¹

theorem chartTolerance_pos (n : ℕ) (κ : ℝ) : 0 < chartTolerance n κ := by
  have := (chartScale_bounds n κ).1
  unfold chartTolerance
  positivity

theorem chartTolerance_bounds (h : ε ≤ chartTolerance n κ) (hε : 0 < ε)
    (hs : s ≤ (chartScale n κ)⁻¹ * (n:ℝ)^10) :
    (n:ℝ)*ε ≤ 1/2 ∧ 300*s ≤ ε⁻¹ - ε := by
  have hp := (chartScale_bounds n κ).1
  have hu : 0 ≤ (chartScale n κ)⁻¹ * (n:ℝ)^10 := by positivity
  have h₀ : 300*((chartScale n κ)⁻¹ * (n:ℝ)^10) + 2*n + 1 ≤ ε⁻¹ := by
    simpa [chartTolerance] using one_div_le_one_div_of_le hε h
  have h₁ : 2*(n:ℝ) ≤ ε⁻¹ := by linarith
  have h₂ := mul_le_mul_of_nonneg_right h₁ hε.le
  rw [inv_mul_cancel₀ hε.ne'] at h₂
  have h₃ : 1 ≤ ε⁻¹ := by linarith
  have h₄ := mul_le_mul_of_nonneg_right h₃ hε.le
  rw [inv_mul_cancel₀ hε.ne'] at h₄
  constructor <;> linarith

end Paper
end AncientKRF
end
