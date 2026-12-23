import FullKRF.FormCompact

/-! # Uniform control on the unit ball of a fixed positive form along an ultrafilter -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
open LinearMap CurvatureTrace
namespace Rigidity

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type*} [Fintype ι]
    {B : LinearMap.BilinForm ℝ V} {A D : Module.End ℝ V}
    {R T : Operator V} {e : Module.Basis ι ℝ V} {c : ℝ}

variable {l : Ultrafilter ℕ}

theorem uniform_unit (hp : ∀ v, v ≠ 0 → 0 < B v v) {P : ℕ → V → Prop}
    (h : ∀ (v : ℕ → V) (x : V), (∀ᶠ i in l, B (v i) (v i) ≤ 1) →
      Tendsto v l (𝓝 x) → ∀ᶠ i in l, P i (v i)) :
    ∀ᶠ i in l, ∀ v, B v v ≤ 1 → P i v := by
  classical
  by_contra hn
  have he : ∀ᶠ i in l, ∃ v, B v v ≤ 1 ∧ ¬P i v :=
    (Ultrafilter.eventually_not.mpr hn).mono fun _ h' => by push Not at h'; exact h'
  let v (i : ℕ) := if hi : ∃ x, B x x ≤ 1 ∧ ¬P i x then hi.choose else 0
  have hv : ∀ᶠ i in l, B (v i) (v i) ≤ 1 ∧ ¬P i (v i) := by
    filter_upwards [he] with i hi
    simp only [v,dite_eq_left hi]
    exact hi.choose_spec
  obtain ⟨x,hx⟩ := form_ultra (f := v) hp ⟨1,hv.mono (fun _ hi => hi.1)⟩
  obtain ⟨i,hi,hp'⟩ := (hv.and (h v x (hv.mono fun _ h' => h'.1) hx)).exists
  exact hi.2 hp'

theorem uniform_two (hp : ∀ v, v ≠ 0 → 0 < B v v) {P : ℕ → V → V → Prop}
    (h : ∀ (v w : ℕ → V) (x y : V), Tendsto v l (𝓝 x) → Tendsto w l (𝓝 y) →
      ∀ᶠ i in l, P i (v i) (w i)) :
    ∀ᶠ i in l, ∀ v, B v v ≤ 1 → ∀ w, B w w ≤ 1 → P i v w := by
  apply uniform_unit hp
  intro v x _ hx
  apply uniform_unit hp
  exact fun w y _ hy => h v w x y hx hy

theorem uniform_quadratic {t : ℝ} (hp : ∀ v, v ≠ 0 → 0 < B v v)
    {F : ℕ → V → ℝ} (hs : ∀ i (c : ℝ) v, F i (c • v) = c^2 * F i v)
    (h : ∀ (v : ℕ → V) (x : V), (∀ᶠ i in l, B (v i) (v i) ≤ 1) → Tendsto v l (𝓝 x) → ∀ᶠ i in l, |F i (v i) - B (v i) (v i)| ≤ t) :
    ∀ᶠ i in l, ∀ v, |F i v - B v v| ≤ t * B v v := by
  have hh := uniform_unit hp (P := fun i x => |F i x - B x x| ≤ t) h
  filter_upwards [hh] with i hi v
  by_cases hv : v = 0
  · have h0 := hs i 0 0
    simp only [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at h0
    simp [hv,h0]
  let a := (Real.sqrt (B v v))⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr (hp _ hv))
  have he : B (a • v) (a • v) = a^2 * B v v := by
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,pow_two,mul_assoc]
  have he' : a^2 * B v v = 1 := by
    rw [show a = (Real.sqrt (B v v))⁻¹ from rfl,inv_pow,Real.sq_sqrt (hp _ hv).le,
      inv_mul_cancel₀ (hp _ hv).ne']
  have ht := hi _ (he.trans he').le
  rw [hs,he,← mul_sub,abs_mul,abs_of_pos (pow_pos ha 2)] at ht
  exact le_of_mul_le_mul_left (ht.trans_eq (by rw [mul_left_comm,he',mul_one])) (pow_pos ha 2)


end Rigidity

end Paper
end AncientKRF
end
