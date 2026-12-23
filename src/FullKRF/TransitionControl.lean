import FullKRF.OverlapBounds
import FullKRF.TransitionBasics

/-! # Control around the common base point after changing normalization -/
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

theorem both_stretch (h : Small n m ε) : P.D.C.Stretch (L n ε) ∧
    P.D.C.reverse.Stretch (L n ε) := by
  have hp := P.D.C.positive
  have hn := mul_le_mul_of_nonneg_left P.D.le (Nat.cast_nonneg n)
  have he (w : P.D.C.U) : P.D.C.errorSq w ≤ P.D.η^2 :=
    (le_add_of_nonneg_left (P.D.C.complexSq_nonneg _ _ _)).trans (P.D.error w)
  obtain ⟨hf,hb⟩ := P.D.C.stretches he (hn.trans h.dim)
  have hl : 1 + 2*((n:ℝ)*P.D.η) ≤ L n ε := by unfold L; linarith
  exact ⟨hf.mono (by positivity) hl,hb.mono (by positivity) hl⟩

theorem margin (h : Small n m ε) (hz : z ∈ P.W) :
    riemannianBallOf P.normMetric z (ε⁻¹/2) ⊆ P.D.C.U ∧
    riemannianBallOf P.D.H (P.image z) (ε⁻¹/2) ⊆ P.D.C.V := by
  obtain ⟨hp,hs,ht⟩ := P.overlap_balls h.tube h.dim hz
  have he : P.image z = (P.D.C.φ ⟨z,hp⟩).val := P.D.C.ambient_apply ⟨z,hp⟩
  rw [he]
  exact ⟨hs,ht⟩

theorem cross_ball (h : Small n m ε) (hz : z ∈ P.W ∩ Q.W)
    (p : M) (hr : 0 < r) :
    riemannianBallOf P.normMetric p r ⊆ riemannianBallOf Q.normMetric p (S n ε*r) := by
  have hi := (P.overlap_scales Q h.half h.dim (h.scalar.trans (by norm_num)) hz).2.2.2
  refine scale_ball P.D.positive Q.D.positive hr h.bounds.2.1 ?_
  unfold S
  linarith [(abs_le.mp hi).2]

theorem back_ball (h : Small n m ε) (hz : z ∈ P.W ∩ Q.W)
    (hr : 0 < r) (hr' : r ≤ ε⁻¹/2) :
    MapsTo P.back (riemannianBallOf P.D.H (P.image z) r)
      (riemannianBallOf Q.normMetric z (S n ε * (L n ε * r))) := by
  have hl : 0 < L n ε := zero_lt_one.trans_le h.bounds.1.1
  have hb : riemannianBallOf P.D.H (P.image z) r ⊆ P.D.C.V :=
    fun _ hu => (P.margin h hz.1).2 (lt_of_lt_of_le hu (ENNReal.ofReal_le_ofReal hr'))
  have hs := P.D.C.stretch_symm_ball hl (P.both_stretch h).2 (P.image_mem hz.1) hb
  have ht : P.D.C.ambient.symm (P.image z) = z := P.back_image hz.1
  rw [ht] at hs
  exact fun u hu => P.cross_ball Q h hz z (mul_pos hl hr) (hs hu)

end MarkedChart

end Paper
end AncientKRF
end
