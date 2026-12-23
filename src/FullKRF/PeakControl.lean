import FullKRF.WindowDecline
import FullKRF.SlabSample

/-! # Persistence at every spatial point after a near maximum of the scalar curvature -/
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
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Metric.Family
variable {S : SolutionFamily (I := 𝓡 n) (M := M)} {i m : ℕ} {Q C ε : ℝ}
namespace FiniteKahler

theorem persistence (n : ℕ) [NeZero n] (κ : ℝ) :
    ∃ A : ℝ, 0 < A ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (S : SolutionFamily (I := 𝓡 n) (M := M)) (J : TangentJ (𝓡 n) M),
      FiniteKahler S J κ → ∀ s t, 1/2 ≤ s → s ≤ t → t ≤ 2 →
        ∀ x, A ≤ S.scalar s x →
          (∀ r ∈ Icc (1/4:ℝ) t, ∀ y, S.scalar r y ≤ 4 * S.scalar s x) →
            ∀ y, S.scalar s y ≤ S.scalar t y + S.scalar s x / 4 := by
  obtain ⟨i,hi⟩ := interior_index.{u} n κ
  obtain ⟨j,hj⟩ := decline_index.{u} n κ (by norm_num : (0:ℝ) < 1/4)
  refine ⟨4*((i:ℝ)+2) + 4*((j:ℝ)+2),by positivity,?_⟩
  intro X _ _ _ _ _ _ U K h a b ha hab hb x hx hu y
  let q := U.scalar a x
  have hq : 0 < q := lt_of_lt_of_le (by positivity) hx
  have hl : 4*((i:ℝ)+2) ≤ q := (le_add_of_nonneg_right (by positivity)).trans hx
  have hl' : 4*((j:ℝ)+2) ≤ q := (le_add_of_nonneg_left (by positivity)).trans hx
  have hs := h.short_life hi x ha hb hq hl rfl hu
  have hm : q * (a-b) ∈ Icc (-depth n) 0 := by
    have h' := (lt_div_iff₀ hq).mp (show b-a < depth n/q by linarith)
    exact ⟨by linarith,mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr hab)⟩
  have hw := hj (h.controlled y ⟨ha.trans hab,hb⟩ hq hl' hu) _ hm
  change (parabolicSolution U b q hq).scalar (q * (a-b)) y ≤
    (parabolicSolution U b q hq).scalar 0 y + 1/4 at hw
  rw [parabolicSolution_scalar] at hw
  change q⁻¹ * U.scalar (b + q*(a-b)/q) y ≤ q⁻¹ * U.scalar (b+0/q) y + 1/4 at hw
  rw [mul_div_cancel_left₀ _ hq.ne',add_sub_cancel,zero_div,add_zero] at hw
  have hh := mul_le_mul_of_nonneg_left hw hq.le
  rw [mul_add,mul_inv_cancel_left₀ hq.ne',mul_inv_cancel_left₀ hq.ne'] at hh
  change U.scalar a y ≤ U.scalar b y + q/4
  linarith

end FiniteKahler

end Paper
end AncientKRF
end
