import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Uniform control transverse to a varying one-dimensional kernel -/
noncomputable section
namespace AncientKRF.Paper.ConstantLine
open Set Filter
open scoped Topology
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} {L : ι → ℝ → V →ₗ[ℝ] ℝ} {t b : ℝ} {u : ℝ → V}
    {p : V →ₗ[ℝ] ℝ}

theorem joint (hc : ∀ i a, ContinuousAt (fun s => L i s a) t) (i : ι) (x : V) :
    ContinuousAt (fun z : ℝ × V => L i z.1 z.2) (t,x) := by
  let e := Module.finBasis ℝ V
  have he (z : ℝ × V) : L i z.1 z.2 = ∑ j, (e.coord j z.2) * L i z.1 (e j) := by
    conv_lhs => rw [← e.sum_repr z.2]
    simp only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply]
  simp_rw [he]
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro j _
  have h₁ : ContinuousAt (fun z : ℝ × V => e.coord j z.2) (t,x) :=
    (e.coord j).continuous_of_finiteDimensional.continuousAt.comp continuousAt_snd
  have h₂ : ContinuousAt (fun z : ℝ × V => L i z.1 (e j)) (t,x) :=
    (hc i (e j)).comp_of_eq (x := (t,x)) continuousAt_fst rfl
  exact h₁.mul h₂

theorem transverse (hc : ∀ i a, ContinuousAt (fun s => L i s a) t)
    (hker : ∀ x, p x = 0 → (∀ i, L i t x = 0) → x = 0)
    {D : ι → ℝ → ℝ} (hd : ∀ i, ContinuousAt (D i) t) (hz : ∀ i, D i t = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ (x : V) (r : ℝ), p x = 0 →
      (∀ i, L i s x + r * D i s = 0) → ‖x‖ ≤ ε * ‖r‖ := by
  let K := Metric.sphere (0 : V) 1 ×ˢ Metric.closedBall (0 : ℝ) ε⁻¹
  have hK : IsCompact K := (isCompact_sphere _ _).prod (isCompact_closedBall _ _)
  let P (s : ℝ) (a : V × ℝ) := p a.1 = 0 → (∀ i, L i s a.1 + a.2 * D i s = 0) → False
  have hp : ∀ᶠ s in 𝓝 t, ∀ a ∈ K, P s a := by
    apply hK.eventually_forall_of_forall_eventually
    rintro ⟨x,r⟩ ⟨hx,_⟩
    have hn : x ≠ 0 := by
      rw [Metric.mem_sphere,dist_zero_right] at hx
      exact norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero)
    let z : ℝ × V × ℝ := (t,x,r)
    by_cases he : p x = 0
    · obtain ⟨i,hi⟩ := not_forall.mp (fun ha => hn (hker _ he ha))
      have hc' : ContinuousAt (fun y : ℝ × V × ℝ => L i y.1 y.2.1 + y.2.2 * D i y.1) z :=
        ((joint hc i x).comp_of_eq (x := z) (continuousAt_fst.prodMk continuousAt_snd.fst) rfl).add
          (continuousAt_snd.snd.mul ((hd i).comp_of_eq (x := z) continuousAt_fst rfl))
      have hne : L i t x + r * D i t ≠ 0 := by rw [hz,mul_zero,add_zero]; exact hi
      filter_upwards [hc'.eventually_ne hne] with y hy
      exact fun _ ha => hy (ha i)
    have hc' : ContinuousAt (fun y : ℝ × V × ℝ => p y.2.1) z :=
      p.continuous_of_finiteDimensional.continuousAt.comp continuousAt_snd.fst
    filter_upwards [hc'.eventually_ne he] with y hy
    exact fun hy' _ => hy hy'
  filter_upwards [hp] with s hs
  intro x r hx hr
  by_contra! he
  have hn : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) he
  apply hs (‖x‖⁻¹ • x, ‖x‖⁻¹ * r)
  · constructor
    · rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,Real.norm_of_nonneg hn.le,
        inv_mul_cancel₀ hn.ne']
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,norm_inv,Real.norm_of_nonneg hn.le]
    exact (inv_mul_le_iff₀ hn).mpr (by rw [← div_eq_mul_inv, le_div_iff₀ hε,mul_comm]; exact he.le)
  · rw [map_smul,hx,smul_zero]
  intro i
  change L i s (‖x‖⁻¹ • x) + ‖x‖⁻¹ * r * D i s = 0
  rw [map_smul,smul_eq_mul,mul_assoc,← mul_add,hr,mul_zero]

end AncientKRF.Paper.ConstantLine
end
