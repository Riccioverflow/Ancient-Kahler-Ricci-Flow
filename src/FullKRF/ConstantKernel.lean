import FullKRF.ConstantDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-! # Rigidity of one-dimensional kernels on a connected time interval -/
noncomputable section
namespace AncientKRF.Paper.ConstantLine
open Set Filter
open scoped Topology
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} {L : ι → ℝ → V →ₗ[ℝ] ℝ} {t b : ℝ} {u : ℝ → V}
    {p : V →ₗ[ℝ] ℝ}

theorem constant {S : Set ℝ} (ho : IsOpen S) (hs : IsPreconnected S)
    (hc : ∀ t ∈ S, ∀ i a, ContinuousAt (fun s => L i s a) t)
    (hu : ∀ t ∈ S, u t ≠ 0 ∧ ∀ i, L i t (u t) = 0)
    (hk : ∀ t ∈ S, ∀ x, (∀ i, L i t x = 0) → ∃ c : ℝ, x = c • u t)
    (hd : ∀ t ∈ S, ∀ i, HasDerivAt (fun s => L i s (u t)) 0 t)
    (ht : t ∈ S) (hb : b ∈ S) : ∃ c : ℝ, u b = c • u t := by
  have h (s) (hs' : s ∈ S) (p : V →ₗ[ℝ] ℝ) (hp : p (u s) ≠ 0) :=
    normalized (hc s hs') ((ho.eventually_mem hs').mono (fun r hr => hu r hr)) (hk s hs') (hd s hs') hp
  apply hs.induction₂' (fun s r => ∃ c : ℝ, u r = c • u s) _ _ ht hb
  · intro s hs'
    obtain ⟨p,hp⟩ : ∃ p : V →ₗ[ℝ] ℝ, p (u s) ≠ 0 := by
      by_contra! hn
      let E := Module.finBasis ℝ V
      apply (hu s hs').1
      rw [← E.sum_repr (u s)]
      exact Finset.sum_eq_zero fun i _ => by
        rw [show E.repr (u s) i = 0 from hn (E.coord i),zero_smul]
    obtain ⟨δ,hδ,hv⟩ := Metric.mem_nhds_iff.mp
      ((ho.eventually_mem hs').and (h s hs' p hp).1)
    have hD (r) (hr : r ∈ Metric.ball s δ) : HasDerivAt (rep p u) 0 r :=
      (h r (hv hr).1 p (hv hr).2).2
    have he (r) (hr : p (u r) ≠ 0) : p (u r) • rep p u r = u r := by
      rw [rep,smul_smul,mul_inv_cancel₀ hr,one_smul]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hδ)] with r hr
    have heq : rep p u r = rep p u s :=
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s δ).isPreconnected
        (fun x hx => (hD x hx).differentiableAt.differentiableWithinAt)
        (fun {x} hx => (hD x hx).deriv) hr (Metric.mem_ball_self hδ)
    constructor
    · refine ⟨p (u r) * (p (u s))⁻¹,?_⟩
      rw [mul_smul]
      change u r = p (u r) • rep p u s
      rw [← heq,he r (hv hr).2]
    refine ⟨p (u s) * (p (u r))⁻¹,?_⟩
    rw [mul_smul]
    change u s = p (u s) • rep p u r
    rw [heq,he s hp]
  rintro s r q _ _ _ ⟨a,ha⟩ ⟨c,hc'⟩
  exact ⟨c*a,by rw [hc',ha,mul_smul]⟩

end AncientKRF.Paper.ConstantLine
end
