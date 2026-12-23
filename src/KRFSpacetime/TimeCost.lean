import KRFPropagation.Modulus

/-! # Changing the terminal time of a reduced-length comparison path

In the square-root time coordinate the target endpoint is at t, the
original endpoint at s. Cut the original path at a = t - δt. Both tails
then have comparable time budgets whenever |s - t| ≤ δ²t. -/

noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.Reduced
set_option maxHeartbeats 1300000

/-- Kinetic energy of the new tail, allowing either time ordering. -/
theorem time_energy {s t a δ K x r A : ℝ}
    (hat : a < t) (hsa : s - a ≤ (1 + δ) * (t - a))
    (hA : 0 ≤ A) (hx : x^2 ≤ (s - a) * (2*A))
    (hr : r ≤ Real.exp (8*K^2*δ)*x) (hr0 : 0 ≤ r) :
    r^2 / (2*(t-a)) ≤ factor K δ * A := by
  have hx' := hx.trans (mul_le_mul_of_nonneg_right hsa (by positivity))
  rw [div_le_iff₀ (by linarith only [hat] : 0 < 2*(t-a))]
  refine (pow_le_pow_left₀ hr0 hr 2).trans ?_
  rw [mul_pow, factor]
  exact (mul_le_mul_of_nonneg_left hx' (sq_nonneg (Real.exp (8*K^2*δ)))).trans_eq (by ring)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ b K T : ℝ} {γ : ℝ → M}

open Harnack.Height
variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] {s t δ : ℝ}

/-- The comparison keeps the pole and spatial endpoint fixed. -/
theorem action_time (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (ht : 0 < t) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hst : |s-t| ≤ δ^2*t) (hγ : ContMDiff 𝓘(ℝ,ℝ) I 1 γ) :
    lCost F.S b (γ 0) (γ s) (t^2) ≤
      factor K δ * lRegularizedAction F.S b γ 0 s + 8*K^2*(δ*t) := by
  let a := t-δ*t
  have ha : t/2 ≤ a := (split_end ht hd hd').1
  have hat : a < t := (split_end ht hd hd').2
  have ha0 := (half_pos ht).le.trans ha
  have he : t-a = δ*t := sub_sub_cancel _ _
  have hh : δ^2*t ≤ δ*t :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hd,hd']) ht.le
  have has : a ≤ s := by linarith only [he,hh,(abs_le.mp hst).1]
  have hsa : s - a ≤ (1+δ)*(t-a) := by
    rw [he]
    linarith only [he,(abs_le.mp hst).2]
  have hr := short_distortion h k hb ht ha hat.le he (γ a) (γ s)
  have hm := time_energy hat hsa (action_nonneg h hb γ has)
    (tail_distance h hb hγ ha0 has) hr ENNReal.toReal_nonneg
  have hp := le_mul_of_one_le_left (action_nonneg h hb γ ha0)
    (factor_ge (K := K) hd.le)
  have hj := replace_tail h k hb ht ha hat hγ (γ s)
  have hadd := lRegularizedAction_add F.S b γ 0 a s (integrable F hb hγ 0 a)
    (integrable F hb hγ a s)
  rw [← hadd]
  have herr : 8*K^2*(t-a) = 8*K^2*(δ*t) := by rw [he]
  linarith only [hj,hm,hp,herr]

/-- Pass to the infimum using smooth competitors, without requiring a minimizer. -/
theorem cost_time (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (hs : 0 < s) (ht : 0 < t) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hst : |s-t| ≤ δ^2*t) (p y : M) :
    lCost F.S b p y (t^2) ≤
      factor K δ * lCost F.S b p y (s^2) + 8*K^2*(δ*t) := by
  have hp : 0 < factor K δ := zero_lt_one.trans_le (factor_ge hd.le)
  by_contra! hbad
  have hcut : lCost F.S b p y (s^2) <
      (lCost F.S b p y (t^2) - 8*K^2*(δ*t)) / factor K δ :=
    (lt_div_iff₀' hp).mpr (by linarith only [hbad])
  obtain ⟨γ,hγ,h0,hy,hlt⟩ :=
    exists_lRegularizedAction_lt_of_lCost_lt_of_preconnected F.S b p y _ (sq_pos_of_pos hs) _ hcut
  rw [Real.sqrt_sq hs.le] at hy hlt
  have hq := action_time h k hb ht hd hd' hst hγ
  rw [h0,hy] at hq
  linarith only [hq,(lt_div_iff₀' hp).mp hlt]

end AncientKRF.Reduced
end
