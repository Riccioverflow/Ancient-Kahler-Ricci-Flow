import FullKRF.InteriorBound

/-! # Finite rescalings at a controlled level and their possible forward lifetime -/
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

variable [ConnectedSpace M]

def controlled (h : FiniteKahler S J κ) (x : M) (ht : t ∈ Icc (1/2:ℝ) 2)
    (hq : 0 < Q) (hl : 4*((i:ℝ)+2) ≤ Q)
    (hu : ∀ s ∈ Icc (1/4:ℝ) t, ∀ y, S.scalar s y ≤ C * Q) :
    FiniteSample.{u} n κ C i := by
  have hs (r : ℝ) (hr : -((i:ℝ)+2) ≤ r) : 1/4 ≤ t + r/Q := by
    have hd : -(1/4:ℝ) ≤ r/Q := (le_div_iff₀ hq).mpr (by linarith)
    linarith [ht.1]
  refine { X := M, S := S, J := J, data := h, p := x, t := t, Q := Q,
             pos := hq, right := ht.2, left := le_trans (by norm_num) (hs _ le_rfl), upper := ?_ }
  intro r hr y _
  rw [parabolicSolution_scalar]
  change Q⁻¹ * S.scalar (t+r/Q) y ≤ C
  rw [← div_eq_inv_mul,div_le_iff₀ hq]
  exact hu _ ⟨hs r (by linarith [hr.1]),add_le_of_nonpos_right
    (div_nonpos_of_nonpos_of_nonneg hr.2 hq.le)⟩ y

theorem short_life (h : FiniteKahler S J κ)
    (hi : ∀ P : FiniteSample.{u} n κ 4 i, P.rescaled.scalar (-depth n) P.p ≠ 1)
    (x : M) (hs : 1/2 ≤ s) (ht : t ≤ 2) (hq : 0 < Q) (hl : 4*((i:ℝ)+2) ≤ Q)
    (hx : S.scalar s x = Q)
    (hu : ∀ r ∈ Icc (1/4:ℝ) t, ∀ y, S.scalar r y ≤ 4 * Q) :
    t < s + depth n/Q := by
  by_contra! hlate
  have ht' : s + depth n/Q ∈ Icc (1/2:ℝ) 2 :=
    ⟨hs.trans (le_add_of_nonneg_right (div_nonneg (depth_pos n).le hq.le)),hlate.trans ht⟩
  apply hi (h.controlled x ht' hq hl (fun r hr => hu r ⟨hr.1,hr.2.trans hlate⟩))
  change (parabolicSolution S (s + depth n / Q) Q hq).scalar (-depth n) x = 1
  rw [parabolicSolution_scalar]
  change Q⁻¹ * S.scalar (s + depth n/Q + -depth n/Q) x = 1
  rw [neg_div,add_neg_cancel_right,hx,inv_mul_cancel₀ hq.ne']

end FiniteKahler

end Paper
end AncientKRF
end
