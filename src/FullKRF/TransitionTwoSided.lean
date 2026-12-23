import FullKRF.TransitionDistance

/-! # Two-sided metric distortion tending to one on a diverging ball -/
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

open Overlap
namespace MarkedChart
omit [SigmaCompactSpace M]
variable {m : ℕ} {ε r : ℝ} {x y z : M}
    (P : MarkedChart G J x m κ ε) (Q : MarkedChart G J y m κ ε)

theorem transition_interior (h : Small n m ε) (hz : z ∈ P.W ∩ Q.W)
    {p : P.D.Y} (hp : p ∈ riemannianBallOf P.D.H (P.image z) (ε⁻¹/512)) :
    p ∈ (P.transition Q).source ∧ P.transition Q p ∈
      riemannianBallOf Q.D.H (Q.image z) (ε⁻¹/64) := by
  have hi : 0 < ε⁻¹ := inv_pos.mpr h.pos
  have hr : 0 < ε⁻¹/512 := by positivity
  have ht := P.transition_ball Q h hz (mem_riemannianBallOf_self _ _ (by positivity))
    hr (by linarith)
  refine ⟨ht.1 hp,?_⟩
  have hb := ht.2 hp
  rw [P.transition_center Q hz.1] at hb
  exact lt_of_lt_of_le hb (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right h.distortion_bounds.2 hr.le).trans_eq (by ring)))

theorem transition_two_sided (h : Small n m ε) (hz : z ∈ P.W ∩ Q.W)
    {p q : P.D.Y} (hp : p ∈ riemannianBallOf P.D.H (P.image z) (ε⁻¹/512))
    (hq : q ∈ riemannianBallOf P.D.H (P.image z) (ε⁻¹/512)) :
    Q.d (P.transition Q p) (P.transition Q q) ≤ distortion n ε * P.d p q ∧
    P.d p q ≤ distortion n ε * Q.d (P.transition Q p) (P.transition Q q) := by
  have hi : 0 < ε⁻¹ := inv_pos.mpr h.pos
  have hm := ENNReal.ofReal_le_ofReal (show ε⁻¹/512 ≤ ε⁻¹/64 by linarith)
  refine ⟨P.transition_upper Q h hz (lt_of_lt_of_le hp hm) (lt_of_lt_of_le hq hm),?_⟩
  obtain ⟨hs,hp'⟩ := P.transition_interior Q h hz hp
  obtain ⟨ht,hq'⟩ := P.transition_interior Q h hz hq
  have h' := Q.transition_upper P h ⟨hz.2,hz.1⟩ hp' hq'
  have h₁ : Q.transition P (P.transition Q p) = p := (P.transition Q).left_inv hs
  have h₂ : Q.transition P (P.transition Q q) = q := (P.transition Q).left_inv ht
  rw [h₁,h₂] at h'
  exact h'

end MarkedChart

end Paper
end AncientKRF
end
