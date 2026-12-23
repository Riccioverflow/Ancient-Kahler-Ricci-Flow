import FullKRF.TransitionBall

/-! # Convergence of the distance distortion on expanding transition domains -/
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

theorem Overlap.Small.distortion_bounds {m : ℕ} {ε : ℝ} (h : Small n m ε) :
    distortion n ε ∈ Icc (1:ℝ) 8 := by
  obtain ⟨⟨hl,hl'⟩,⟨hs,hs'⟩⟩ := h.bounds
  have hp := zero_lt_one.trans_le hl
  have hq := zero_lt_one.trans_le hs
  have h₁ := mul_le_mul hs hl zero_le_one hq.le
  have h₂ := mul_le_mul hs' hl' hp.le (by norm_num)
  exact ⟨by simpa [distortion] using mul_le_mul hl h₁ (by norm_num : (0:ℝ) ≤ 1*1) hp.le,
    (mul_le_mul hl' h₂ (mul_pos hq hp).le (by norm_num)).trans (by norm_num)⟩

open Overlap
namespace MarkedChart
omit [SigmaCompactSpace M]
variable {m : ℕ} {ε r : ℝ} {x y z : M}
    (P : MarkedChart G J x m κ ε) (Q : MarkedChart G J y m κ ε)

abbrev d (p q : P.D.Y) := (riemannianEDistOf P.D.H p q).toReal

theorem transition_upper (h : Small n m ε) (hz : z ∈ P.W ∩ Q.W)
    {p q : P.D.Y} (hp : p ∈ riemannianBallOf P.D.H (P.image z) (ε⁻¹/64))
    (hq : q ∈ riemannianBallOf P.D.H (P.image z) (ε⁻¹/64)) :
    Q.d (P.transition Q p) (P.transition Q q) ≤ distortion n ε * P.d p q := by
  let : ConnectedSpace P.D.Y := P.D.model.connected
  let : ConnectedSpace Q.D.Y := Q.D.model.connected
  have hi : 0 < ε⁻¹ := inv_pos.mpr h.pos
  have hb : P.d p q < ε⁻¹/16 := by
    apply (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mp
    apply lt_of_le_of_lt (riemannianEDistOf_triangle P.D.H p (P.image z) q)
    rw [riemannianEDistOf_comm P.D.H p]
    refine (ENNReal.add_lt_add hp hq).trans_le ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hp' : p ∈ riemannianBallOf P.D.H (P.image z) (ε⁻¹/16) :=
    lt_of_lt_of_le hp (ENNReal.ofReal_le_ofReal (by linarith))
  have ht : Tendsto (fun r : ℝ => distortion n ε * r) (𝓝[>] (P.d p q))
      (𝓝 (distortion n ε * P.d p q)) :=
    (continuous_const.mul continuous_id').continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hb)] with r hr hr'
  have hr₀ : P.d p q < r := hr
  have hq' : q ∈ riemannianBallOf P.D.H p r :=
    (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr hr₀
  have hs := (P.transition_ball Q h hz hp' (ENNReal.toReal_nonneg.trans_lt hr₀) hr').2 hq'
  exact ((ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mp hs).le

end MarkedChart

end Paper
end AncientKRF
end
