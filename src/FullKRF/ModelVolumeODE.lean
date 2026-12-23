import KRFRank.FlowIntegral

/-! # A scalar trace gap bounds squared volume at all sufficiently early times -/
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

open TwoPlanes MeasureTheory

theorem square_growth {V R : ℝ → ℝ} {d : ℕ}
    (hV : ∀ r : ℝ, 0 < r → HasDerivAt V (R r * V r) r)
    (hR : ∀ r : ℝ, 0 < r → 2*r * R r ≤ d) {T : ℝ} (hT : 1 ≤ T) :
    (V T)^2 ≤ (V 1)^2 * T^d := by
  let f (r : ℝ) := (V r)^2 / r^d
  have hd (r : ℝ) (hr : 0 < r) : ∃ u ≤ (0:ℝ), HasDerivAt f u r := by
    refine ⟨_,?_,((hV r hr).pow 2).div ((hasDerivAt_id' r).pow d) (by positivity)⟩
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have he : r * ((d:ℝ) * r^(d-1)) = d * r^d := by
      cases d with
      | zero => simp
      | succ k => rw [Nat.succ_sub_one,pow_succ]; ring
    apply le_of_mul_le_mul_left _ hr
    have hh := mul_le_mul_of_nonneg_right (hR r hr)
      (show 0 ≤ V r ^ 2 * r ^ d by positivity)
    norm_num
    linarith only [hh,congrArg (fun z : ℝ => z * (V r)^2) he]
  have hdec : AntitoneOn f (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun r hr => (hd r hr).choose_spec.2.continuousAt.continuousWithinAt
    · exact fun r hr => (hd r (interior_subset hr)).choose_spec.2.differentiableAt.differentiableWithinAt
    · intro r hr
      obtain ⟨v,hv,hv'⟩ := hd r (interior_subset hr)
      rwa [hv'.deriv]
  have hp := zero_lt_one.trans_le hT
  have h := hdec (mem_Ioi.mpr (zero_lt_one : (0:ℝ) < 1)) (mem_Ioi.mpr hp) hT
  simp only [f,one_pow,div_one] at h
  exact (div_le_iff₀ (by positivity)).mp h

local instance volumeMeas : MeasurableSpace M := borel M
local instance volumeBorel : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M]

theorem volume_growth_of_scalar (F : AncientFlow (𝓡 n) M)
    (x : M) (hc : ∀ t < 0, ∀ y, F.S.scalar t y = F.S.scalar t x)
    {d : ℕ} (hb : ∀ r : ℝ, 0 < r → 2*r * F.S.scalar (-r) x ≤ d)
    {T : ℝ} (hT : 1 ≤ T) :
    totalVolume F (-T) ^ 2 ≤ totalVolume F (-1)^2 * T ^ d := by
  apply square_growth (V := fun r => totalVolume F (-r)) (R := fun r => F.S.scalar (-r) x) _ hb hT
  intro r hr
  have ht := neg_lt_zero.mpr hr
  have he : integratedScalar F (-r) = F.S.scalar (-r) x * totalVolume F (-r) := by
    have ha : F.S.scalar (-r) = fun _ => F.S.scalar (-r) x := funext (hc _ ht)
    unfold integratedScalar totalVolume flowIntegral
    rw [ha,integral_const,integral_const,smul_eq_mul,smul_eq_mul,mul_one]
    ring
  simpa only [he,mul_neg,mul_one,neg_neg] using!
    (volume_time F ht).comp r (hasDerivAt_id' r).neg

end Paper
end AncientKRF
end
