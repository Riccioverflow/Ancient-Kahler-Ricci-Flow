import FullKRF.ChartScalar
import FullKRF.OverlapBalls
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! # Quantitative distortion parameters for the overlapping normalized charts -/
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

variable {m : ℕ} {ε : ℝ}
namespace Overlap

structure Small (n m : ℕ) (ε : ℝ) : Prop where
  pos : 0 < ε
  half : ε ≤ 1/2
  tube : ε ≤ tubeThreshold m 1
  dim : (n:ℝ)*ε ≤ 1/2
  scalar : scalarError n * ε ≤ 1/8

theorem small (n m : ℕ) : ∀ᶠ ε in 𝓝[>] (0:ℝ), Small n m ε := by
  have h₁ : ∀ᶠ ε in 𝓝 (0:ℝ), ε ≤ 1/2 := ge_mem_nhds (by norm_num)
  have h₂ : ∀ᶠ ε in 𝓝 (0:ℝ), ε ≤ tubeThreshold m 1 := ge_mem_nhds (tubeThreshold_pos _ _)
  have h₃ : ∀ᶠ ε in 𝓝 (0:ℝ), (n:ℝ)*ε ≤ 1/2 :=
    ((continuous_const.mul continuous_id').tendsto _).eventually (ge_mem_nhds (by norm_num))
  have h₄ : ∀ᶠ ε in 𝓝 (0:ℝ), scalarError n * ε ≤ 1/8 :=
    ((continuous_const.mul continuous_id').tendsto _).eventually (ge_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,h₁.filter_mono nhdsWithin_le_nhds,
    h₂.filter_mono nhdsWithin_le_nhds,h₃.filter_mono nhdsWithin_le_nhds,
    h₄.filter_mono nhdsWithin_le_nhds] with ε he ha hb hc hd
  exact ⟨he,ha,hb,hc,hd⟩

def L (n : ℕ) (ε : ℝ) := 1 + 2*((n:ℝ)*ε)
def S (n : ℕ) (ε : ℝ) := 1 + 4*(scalarError n*ε)
def distortion (n : ℕ) (ε : ℝ) := L n ε * (S n ε * L n ε)

theorem distortion_tends (n : ℕ) : Tendsto (distortion n) (𝓝 0) (𝓝 1) := by
  have h : Continuous (distortion n) := by unfold distortion S L; fun_prop
  simpa only [distortion,S,L,mul_zero,add_zero,mul_one] using h.tendsto (0:ℝ)

theorem Small.bounds (h : Small n m ε) : L n ε ∈ Icc (1:ℝ) 2 ∧ S n ε ∈ Icc (1:ℝ) 2 := by
  have he := h.pos
  have hs := scalarError_nonneg n
  unfold L S
  exact ⟨⟨le_add_of_nonneg_right (by positivity),by linarith [h.dim]⟩,
    ⟨le_add_of_nonneg_right (by positivity),by linarith [h.scalar]⟩⟩

omit [SigmaCompactSpace M] [T2Space M] in
theorem scale_ball {x : M} {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hc : 1 ≤ S n ε) (hd : b/a ≤ S n ε) :
    riemannianBallOf (scaleMetric a ha G) x r ⊆
      riemannianBallOf (scaleMetric b hb G) x (S n ε*r) := by
  have h : Real.sqrt (b/a) ≤ S n ε :=
    Real.sqrt_le_iff.mpr ⟨by linarith,hd.trans (by nlinarith)⟩
  rw [Real.sqrt_div hb.le] at h
  have h' : Real.sqrt b * (r / Real.sqrt a) ≤ S n ε * r := by
    rw [← mul_div_assoc,mul_comm (Real.sqrt b),mul_div_assoc,mul_comm r]
    exact mul_le_mul_of_nonneg_right h hr.le
  have hh := riemannianBallOf_scaleMetric a ha G x (r / Real.sqrt a)
  rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr ha).ne'] at hh
  rw [hh,← riemannianBallOf_scaleMetric b hb G]
  exact fun _ hw => lt_of_lt_of_le hw (ENNReal.ofReal_le_ofReal h')

end Overlap

end Paper
end AncientKRF
end
