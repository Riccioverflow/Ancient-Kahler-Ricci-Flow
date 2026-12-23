import FullKRF.ConstantTransverse
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # The normalized representative of a kernel line has zero derivative -/
noncomputable section
namespace AncientKRF.Paper.ConstantLine
open Set Filter
open scoped Topology
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} {L : ι → ℝ → V →ₗ[ℝ] ℝ} {t b : ℝ} {u : ℝ → V}
    {p : V →ₗ[ℝ] ℝ}

def rep (p : V →ₗ[ℝ] ℝ) (u : ℝ → V) (t : ℝ) := (p (u t))⁻¹ • u t

theorem normalized
    (hc : ∀ i a, ContinuousAt (fun s => L i s a) t)
    (hu : ∀ᶠ s in 𝓝 t, u s ≠ 0 ∧ ∀ i, L i s (u s) = 0)
    (hk : ∀ x, (∀ i, L i t x = 0) → ∃ c : ℝ, x = c • u t)
    (hd : ∀ i, HasDerivAt (fun s => L i s (u t)) 0 t) (hp : p (u t) ≠ 0) :
    (∀ᶠ s in 𝓝 t, p (u s) ≠ 0) ∧ HasDerivAt (rep p u) 0 t := by
  have he (s) (hs : p (u s) ≠ 0) : p (rep p u s) = 1 := by
    rw [rep,map_smul,smul_eq_mul,inv_mul_cancel₀ hs]
  have hh (x : V) (hx : p x = 0) (hl : ∀ i, L i t x = 0) : x = 0 := by
    obtain ⟨c,rfl⟩ := hk x hl
    rw [map_smul,smul_eq_mul] at hx
    rw [(mul_eq_zero.mp hx).resolve_right hp,zero_smul]
  let f (i : ι) (s : ℝ) := L i s (rep p u t)
  have hr (i) : HasDerivAt (f i) 0 t := by
    simp only [f,rep,map_smul,smul_eq_mul]
    simpa only [mul_zero] using (hd i).const_mul (p (u t))⁻¹
  have H := fun {ε : ℝ} (hε : 0 < ε) =>
    transverse hc hh (D := fun i => dslope (f i) t)
      (fun i => continuousAt_dslope_same.mpr (hr i).differentiableAt)
      (fun i => (dslope_same _ _).trans (hr i).deriv) hε
  have hn : ∀ᶠ s in 𝓝 t, p (u s) ≠ 0 := by
    filter_upwards [H zero_lt_one,hu] with s hs h
    intro hz
    have hle := hs (u s) 0 hz (fun i => by rw [h.2,zero_mul,add_zero])
    simp only [norm_zero,mul_zero] at hle
    exact (norm_pos_iff.mpr h.1).not_ge hle
  refine ⟨hn,hasDerivAt_iff_tendsto_slope.mpr ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu' := hu.self_of_nhds
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (H (half_pos hε)),
    eventually_nhdsWithin_of_eventually_nhds hu, eventually_nhdsWithin_of_eventually_nhds hn,
    self_mem_nhdsWithin] with s hs h hs' hst
  have hv : s ≠ t := hst
  rw [dist_zero_right]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  have heq : ε / 2 = ε / 2 * ‖(1:ℝ)‖ := by rw [norm_one,mul_one]
  rw [heq]
  apply hs
  · rw [slope_def_module]
    simp only [map_smul,map_sub,he s hs',he t hp,sub_self,smul_zero]
  intro i
  rw [dslope_of_ne _ hv,one_mul,slope_def_module,slope_def_module,map_smul,map_sub]
  have ht : f i t = 0 := by simp only [f,rep,map_smul,hu'.2,smul_zero]
  have hz : L i s (rep p u s) = 0 := by rw [rep,map_smul,h.2,smul_zero]
  rw [ht,hz,sub_zero,zero_sub,smul_neg]
  exact neg_add_cancel _

end AncientKRF.Paper.ConstantLine
end
