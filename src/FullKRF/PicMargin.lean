import FullKRF.PicPerturbPlanes

/-! # A positive lower bound for the deformed curvature near the round metric -/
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

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open DifferentialGeometry.Geometry.Metric.Convergence
omit [SigmaCompactSpace M]
variable {H : SmoothRiemannianMetric (𝓡 n) M} {ε k : ℝ}

def margin (n : ℕ) (k s ε : ℝ) : ℝ :=
  k * ((1 - 8*ε)^2 - (16*ε)^2) - 46336*ε - s * (1 + (8+3840*(n:ℝ))*ε) +
    s^2 * ((n:ℝ)/2 - ε)

theorem RoundModel.exists_margin (h : RoundModel G k) (hd : 0 < n) (s : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/8 ∧ 0 < margin n k s ε := by
  have hn : (0:ℝ) < n := by exact_mod_cast hd
  have he : margin n k s 0 =
      k - 1/(2*(n:ℝ)) + ((n:ℝ)*s-1)^2/(2*(n:ℝ)) := by
    unfold margin
    field_simp
    ring
  have hpos : 0 < margin n k s 0 := by
    rw [he]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr h.gap) (by positivity)
  have hc : Continuous (margin n k s) := by unfold margin; fun_prop
  have ha : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < margin n k s ε :=
    hc.continuousAt.continuousWithinAt.eventually (Ioi_mem_nhds hpos)
  obtain ⟨ε,hε,hε'⟩ := (ha.and (eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/8)))).exists
  exact ⟨ε,hε'.1,hε'.2.le,hε⟩

theorem JetClose.margin_le (h : JetClose H G x ε) (hg : RoundModel G k)
    (hs : 0 < s) (ht : (n:ℝ)/2 - ε ≤ metricScalarAt H x)
    (hu : Balanced H u v) : margin n k s ε ≤ pinch H s u v := by
  have hm : 0 ≤ 1 - 8*ε := by linarith only [h.small]
  have h₁ : (1-8*ε)^2 ≤ mag G u * mag G v := by
    rw [pow_two]
    exact mul_le_mul (h.magnitude hu.first).1 (h.magnitude hu.second).1 hm (mag_nonneg _ _)
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (h.hermitian hu) 2
  have h₃ := mul_le_mul_of_nonneg_left (sub_le_sub h₁ h₂) hg.pos.le
  have h₄ := (h₃.trans (hg.lower.arbitrary u v))
  have h₅ : rho H u + rho H v ≤ 1 + (8+3840*(n:ℝ))*ε := by
    linarith only [h.rho_upper hg hu.first,h.rho_upper hg hu.second]
  unfold margin pinch
  exact add_le_add (sub_le_sub ((sub_le_sub h₄ (le_refl (46336*ε))).trans (h.sec_lower hg hu))
    (mul_le_mul_of_nonneg_left h₅ hs.le)) (mul_le_mul_of_nonneg_left ht (sq_nonneg _))

end Deform

end Isotropic

end Paper
end AncientKRF
end
