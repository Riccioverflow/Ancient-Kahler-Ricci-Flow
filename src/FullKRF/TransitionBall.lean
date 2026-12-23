import FullKRF.TransitionControl

/-! # Quantitative two-point control of transitions on expanding balls -/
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

theorem transition_ball (h : Small n m ε) (hz : z ∈ P.W ∩ Q.W)
    {p : P.D.Y} (hp : p ∈ riemannianBallOf P.D.H (P.image z) (ε⁻¹/16))
    (hr : 0 < r) (hr' : r ≤ ε⁻¹/16) :
    riemannianBallOf P.D.H p r ⊆ (P.transition Q).source ∧
    MapsTo (P.transition Q) (riemannianBallOf P.D.H p r)
      (riemannianBallOf Q.D.H (P.transition Q p) (distortion n ε*r)) := by
  have he := h.pos
  have hi : 0 < ε⁻¹ := by positivity
  have hl : 0 < L n ε := zero_lt_one.trans_le h.bounds.1.1
  have hs : 0 < S n ε := zero_lt_one.trans_le h.bounds.2.1
  have hle : S n ε * L n ε ≤ 4 :=
    (mul_le_mul h.bounds.2.2 h.bounds.1.2 hl.le (by norm_num)).trans (by norm_num)
  have hV := inside_ball _ (P.margin h hz.1).2 hp (by positivity) hr (by linarith)
  have hv : p ∈ P.D.C.V := hV (mem_riemannianBallOf_self _ p hr)
  have hu := P.back_ball Q h hz (show 0 < ε⁻¹/16 by positivity) (by linarith) hp
  have hb : S n ε*(L n ε*(ε⁻¹/16)) + S n ε*(L n ε*r) ≤ ε⁻¹/2 := by
    rw [← mul_assoc,← mul_assoc]
    have ht := mul_le_mul_of_nonneg_right hle (div_nonneg hi.le (by norm_num : (0:ℝ) ≤ 16))
    have ht' := mul_le_mul_of_nonneg_right hle hr.le
    linarith
  have hU := inside_ball _ (Q.margin h hz.2).1 hu (by positivity) (by positivity) hb
  have hq : P.back p ∈ Q.D.C.U := hU (mem_riemannianBallOf_self _ _ (by positivity))
  have ht : MapsTo P.back (riemannianBallOf P.D.H p r)
      (riemannianBallOf Q.normMetric (P.back p) (S n ε * (L n ε * r))) :=
    fun _ hu' => P.cross_ball Q h hz _ (mul_pos hl hr)
      (P.D.C.stretch_symm_ball hl (P.both_stretch h).2 hv hV hu')
  refine ⟨fun u hu' => ⟨hV hu',hU (ht hu')⟩,?_⟩
  rw [distortion,mul_assoc,mul_assoc]
  exact (Q.D.C.stretch_ball hl (Q.both_stretch h).1 hq hU).comp ht

theorem transition_domain (h : Small n m ε) (hz : z ∈ P.W ∩ Q.W) :
    riemannianBallOf P.D.H (P.image z) (ε⁻¹/16) ⊆ (P.transition Q).source ∧
    riemannianBallOf Q.D.H (Q.image z) (ε⁻¹/16) ⊆ (P.transition Q).target := by
  have he := h.pos
  have hr : 0 < ε⁻¹/16 := by positivity
  exact ⟨(P.transition_ball Q h hz (mem_riemannianBallOf_self _ _ hr) hr le_rfl).1,
    (Q.transition_ball P h ⟨hz.2,hz.1⟩ (mem_riemannianBallOf_self _ _ hr) hr le_rfl).1⟩

end MarkedChart

end Paper
end AncientKRF
end
