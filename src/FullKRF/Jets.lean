import FullKRF.Volumes
import KRFScaleLower.Slab
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalBall

/-! # Uniform local estimates on the marked sequence -/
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
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

namespace Blowups
variable (B : Blowups J κ) [NeZero n] [ConnectedSpace M]

/-- Shi's local estimates on a fixed ball are uniform along the tail. -/
theorem derivatives (r : ℝ) (hr : 0 < r) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in atTop, ∀ t ∈ Icc (-r) 0,
      ∀ y ∈ riemannianClosedBallOf ((B.flow i).S.metric 0) (B.point i) r,
        curvDerivNorm m ((B.flow i).S.metric t) y ≤ D := by
  let K := 8 * (n:ℝ)^2
  let a := -(2*r)
  let R := 4*r
  let d := Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  let τ := ((0:ℝ)-a)/4
  let L := Real.exp ((d:ℝ)^2 * K * (0-a))
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hk : 0 < K := by unfold K; positivity
  have hR : 0 < R := by unfold R; positivity
  have ha : a < 0 := by unfold a; linarith
  have hτ : 0 < τ := by unfold τ; linarith
  refine ⟨shiLocalUniformBound d m (K * τ) ((R / (4 * L)) * Real.sqrt K /
    (4 * Real.exp ((d:ℝ)^2 * K * τ))) * K / Real.sqrt τ ^ m,?_,?_⟩
  · exact div_nonneg (mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hk.le) (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with i hi
  have hi' : R ≤ (i:ℝ) := hi
  have hc : ∀ t ∈ Icc a 0, ∀ y ∈ riemannianClosedBallOf ((B.flow i).S.metric 0) (B.point i) R,
      curvDerivNormSq 0 ((B.flow i).S.metric t) y ≤ K^2 := by
    intro t ht y hy
    have ht' : -(i:ℝ) ≤ t := by unfold a at ht; unfold R at hi'; linarith [ht.1]
    have he := B.estimate i ⟨ht',ht.2⟩ y (riemannianClosedBallOf_mono _ _ hi' hy)
    have he' := pow_le_pow_left₀ (show 0 ≤ rmNorm ((B.flow i).S.metric t) y from
      Real.sqrt_nonneg _) he 2
    rw [rmNorm_square] at he'
    exact he'
  intro t ht y hy
  apply shi_curvDerivNorm_on_terminal_ball (B.flow i).S (B.flow i).onPast ha hk hR
    (fun _ h => h.2) (fun _ h => h.2) (B.point i) (B.compact i R) hc m t _ y
  · rw [show R / 4 = r by unfold R; ring]
    exact hy
  · rw [show (a+0)/2 = -r by unfold a; ring]
    exact ht

end Blowups

end Paper
end AncientKRF
end
