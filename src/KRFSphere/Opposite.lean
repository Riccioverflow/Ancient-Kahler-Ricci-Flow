import KRFSphere.PositiveTest
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Detection of a single sectional curvature by opposite variations -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace AncientKRF.Sphere.Ray
set_option maxHeartbeats 700000

def gain (K ψ : ℝ → ℝ) (B ε L t : ℝ) : ℝ :=
  4*ε*(1-t/L)*ψ t*K t - 2*B*(ε*deriv ψ t)^2

theorem continuous_gain {K ψ : ℝ → ℝ} {L : ℝ} (hc : ContinuousOn K (Icc 0 L))
    (hs : ContDiff ℝ ∞ ψ) (B ε : ℝ) : ContinuousOn (gain K ψ B ε L) (Icc 0 L) := by
  have hd := hs.continuous_deriv (by simp)
  have hp := hs.continuous
  unfold gain
  fun_prop

theorem integrated_gain {K ψ : ℝ → ℝ} {D L : ℝ} (hD : 0 < D) (hL : D ≤ L)
    (hc : ∀ A : ℝ, ContinuousOn K (Icc 0 A))
    (hs : ContDiff ℝ ∞ ψ) (hz : ∀ s, D ≤ s → ψ s = 0 ∧ deriv ψ s = 0)
    (B ε : ℝ) :
    (∫ t in (0:ℝ)..L, gain K ψ B ε L t) =
      4*ε*(∫ t in (0:ℝ)..D, ψ t*K t) -
        4*ε/L*(∫ t in (0:ℝ)..D, t*(ψ t*K t)) -
        2*B*ε^2*(∫ t in (0:ℝ)..D, (deriv ψ t)^2) := by
  have hg := continuous_gain (hc L) hs B ε
  have h₁ := (hg.mono (Icc_subset_Icc_right hL)).intervalIntegrable_of_Icc (μ := volume) hD.le
  have h₂ := (hg.mono (Icc_subset_Icc_left hD.le)).intervalIntegrable_of_Icc (μ := volume) hL
  have h₃ : (∫ t in D..L, gain K ψ B ε L t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := D) (b := L) (μ := volume)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hL] at ht
    simp [gain,(hz t ht.1).1,(hz t ht.1).2]
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,h₃,add_zero]
  have ha : ContinuousOn (fun t => ψ t * K t) (Icc 0 D) :=
    hs.continuous.continuousOn.mul (hc D)
  have hb : ContinuousOn (fun t => t * (ψ t * K t)) (Icc 0 D) :=
    continuousOn_id.mul ha
  have hi := (ha.const_mul (4*ε)).intervalIntegrable_of_Icc (μ := volume) hD.le
  have hj := (hb.const_mul (4*ε/L)).intervalIntegrable_of_Icc (μ := volume) hD.le
  have hk : IntervalIntegrable (fun t => 2*B*ε^2 * (deriv ψ t)^2) volume 0 D :=
    (((hs.continuous_deriv (by simp)).pow 2).const_mul
    (2*B*ε^2)).intervalIntegrable (μ := volume) 0 D
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub hi hj,
    ← intervalIntegral.integral_sub (hi.sub hj) hk]
  apply intervalIntegral.integral_congr
  intro s _
  unfold gain
  ring

theorem nonpos_of_gain {K : ℝ → ℝ} (hc : ∀ L : ℝ, ContinuousOn K (Icc 0 L))
    {B : ℝ} (hb : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → ψ 0 = 0 →
      ∀ ε L : ℝ, 0 < L → ψ L = 0 → (∫ t in (0:ℝ)..L, gain K ψ B ε L t) ≤ 2*B/L)
    (t : ℝ) (ht : 0 ≤ t) : K t ≤ 0 := by
  by_contra! h
  obtain ⟨D,hD,ψ,hs,hz,he,hp⟩ := positive_test hc ht h
  let P := ∫ t in (0:ℝ)..D, ψ t*K t
  let T := ∫ t in (0:ℝ)..D, t*(ψ t*K t)
  let Q := ∫ t in (0:ℝ)..D, (deriv ψ t)^2
  have hm (ε : ℝ) (hε : 0 < ε) : 4*P ≤ (2*B*Q)*ε := by
    have hlim : Tendsto (fun L : ℝ => (2*B+4*ε*T)/L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h' : 4*ε*P - 2*B*ε^2*Q ≤ 0 := by
      apply ge_of_tendsto hlim
      filter_upwards [eventually_ge_atTop D] with L hL
      have hi := hb ψ hs hz ε L (hD.trans_le hL) (he L hL).1
      rw [integrated_gain hD hL hc hs he] at hi
      change 4*ε*P - 4*ε/L*T - 2*B*ε^2*Q ≤ 2*B/L at hi
      simp only [div_eq_mul_inv] at hi ⊢
      linarith only [hi]
    apply le_of_mul_le_mul_left _ hε
    linarith only [h']
  have hlim : Tendsto (fun ε : ℝ => (2*B*Q)*ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2*B*Q)).mul
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  have h' : 4*P ≤ 0 := ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hm)
  change 0 < P at hp
  linarith

end AncientKRF.Sphere.Ray
end
