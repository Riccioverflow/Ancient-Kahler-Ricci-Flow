import FullKRF.LocalCore

/-! # Time and length margins at the chosen curvature scale -/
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
variable {D a r : ℝ} {p x y : M}


/-- The auxiliary two units in the length and time margins keep the
zero-index case and the closed window endpoint uniform. -/
def margin (n i : ℕ) : ℝ := 512 * (n:ℝ) * ((i:ℝ)+2)

theorem peak_scale {L : ℝ} (hn : 2 ≤ n)
    (hq : 0 < Q) (hL : 0 < L) (hL' : L ≤ 1) (ht : t-a ≤ 1)
    (h : margin n i ^ 2 < (t-a)*Q*L^2) :
    (a+t)/2 ≤ t - ((i:ℝ)+2)/Q ∧
    (i:ℝ)/Real.sqrt Q < L/8 ∧
    2*(1/Real.sqrt Q) ≤ L/8 ∧
    32*(n:ℝ)*Real.sqrt Q*(((i:ℝ)+2)/Q) ≤ L/8 := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hi : 0 ≤ (i:ℝ) := by positivity
  have hw : (i:ℝ)+2 ≤ (n:ℝ)*(i+2) := by nlinarith
  have hl : 512*((i:ℝ)+2) ≤ margin n i := by unfold margin; linarith
  have hm : 0 < margin n i := by linarith
  have hh : 0 < (t-a)*Q := by
    by_contra! he
    exact (mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg L)).not_gt
      ((sq_nonneg _).trans_lt h)
  have hu : margin n i ^ 2 < (t-a)*Q :=
    h.trans_le (mul_le_of_le_one_right hh.le (by nlinarith))
  have hs : margin n i < L*Real.sqrt Q := by
    have he : margin n i ^ 2 < (L*Real.sqrt Q)^2 := by
      rw [mul_pow, Real.sq_sqrt hq.le,mul_comm]
      exact h.trans_le (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hq.le ht) (sq_nonneg L))
    exact (sq_lt_sq₀ hm.le (by positivity)).mp he
  have hp := Real.sqrt_pos.mpr hq
  refine ⟨?_,?_,?_,?_⟩
  · rw [le_sub_comm,div_le_iff₀ hq]
    nlinarith
  · rw [div_lt_iff₀ hp]
    linarith
  · rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith
  · rw [← mul_div_assoc,div_le_iff₀ hq]
    have hh' := mul_le_mul_of_nonneg_right hs.le hp.le
    rw [mul_assoc L,← sq,Real.sq_sqrt hq.le] at hh'
    unfold margin at hh'
    linarith [mul_pos hL hq]

end Paper
end AncientKRF
end
