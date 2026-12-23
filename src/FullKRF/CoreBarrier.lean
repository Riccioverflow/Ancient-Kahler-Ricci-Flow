import FullKRF.LocalRate

/-! # An integrated square-root distance bound at the first time of the slab -/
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


namespace UnitFlow
variable [ConnectedSpace M] (h : UnitFlow S J p D κ)
include h

/-- Improve the radius of the retained ball strictly, all the way to the
initial time where the curvature estimate itself is singular. -/
theorem improve (hn : 2 ≤ n) (hi : IsEmpty (GrowthCylinder.{u} n (κ / 8^n) i))
    {B : ℝ} (hB : 64 ≤ B) (hK : 64 * margin n i ^ 2 ≤ B^2)
    (hD : 64*(n:ℝ)*B*Real.sqrt D ≤ 1/64)
    (ha : a ∈ Icc (-D) 0) (hh : Retains S p a)
    (hy : y ∈ riemannianClosedBallOf (S.metric 0) p (1/16)) :
    capDist S p a y < 1/8 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < B := by linarith
  let W := 64*(n:ℝ)*B
  have hW : 0 < W := by unfold W; positivity
  let f := fun z : ℝ => 5/64 + W*(Real.sqrt (-a) - Real.sqrt (-z-a))
  have hu : 0 ≤ -a := neg_nonneg.mpr ha.2
  have hm : -a ≤ D := by linarith [ha.1]
  have hf (z : ℝ) (hz : z ∈ Icc 0 (-a)) : 5/64 ≤ f z ∧ f z ≤ 6/64 := by
    have h₁ := Real.sqrt_le_sqrt (show -z-a ≤ -a by linarith [hz.1])
    have h₂ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) hW.le
    have h₃ := mul_nonneg hW.le (Real.sqrt_nonneg (-z-a))
    unfold f
    exact ⟨le_add_of_nonneg_right (mul_nonneg hW.le (sub_nonneg.mpr h₁)),
      by linarith [h₂.trans hD]⟩
  have h₀ : capDist S p (-0) y < f 0 := by
    rw [neg_zero]
    exact (cap_le (by norm_num : (0:ℝ) ≤ 1/16) hy).trans_lt
      (lt_of_lt_of_le (by norm_num) (hf 0 ⟨le_rfl,hu⟩).1)
  have he : capDist S p (- -a) y ≤ f (-a) := by
    apply h.compare hn le_rfl hm hu f (by unfold f; fun_prop) h₀
    intro z hz
    have h₁ : 0 < -z-a := by linarith [hz.2]
    have h₂ : -z-a ≤ 1 := by linarith [hz.1,h.short]
    have h₃ : Real.sqrt (-z-a) ≤ 1 := by simpa using Real.sqrt_le_sqrt h₂
    have h₄ := Real.sqrt_pos.mpr h₁
    have h₅ : Real.sqrt (-z-a)/B ≤ 1/64 := (div_le_iff₀ hp).mpr (by linarith)
    obtain ⟨hlo,hhi⟩ := hf z (Ioo_subset_Icc_self hz)
    refine ⟨Real.sqrt (-z-a)/B,W/(2*Real.sqrt (-z-a)),by positivity,by linarith,
      by linarith,?_,?_,?_⟩
    · have hd := (((hasDerivAt_id' z).neg.sub_const a).sqrt h₁.ne').const_sub (Real.sqrt (-a))
      convert (hd.const_mul W).const_add (5/64) using 1
      simp only [Pi.neg_apply]
      ring
    · unfold W
      field_simp
      linarith
    · intro x hx
      have hsc := h.typeI hn hi ha.1 hh (b := -z) ⟨by linarith,by linarith [hz.1]⟩
        (y := x) (by linarith)
      rw [div_pow,Real.sq_sqrt h₁.le,div_div_eq_mul_div, le_div_iff₀ h₁,mul_comm]
      exact hsc.trans (hK.trans (by nlinarith [sq_nonneg B]))
  rw [neg_neg] at he
  exact he.trans_lt ((hf (-a) ⟨hu,le_rfl⟩).2.trans_lt (by norm_num))

end UnitFlow

end Paper
end AncientKRF
end
