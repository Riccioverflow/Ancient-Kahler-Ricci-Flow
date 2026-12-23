import KRFBarrier.Localize

/-! # Normalization does not change the cone of paired tests. -/
noncomputable section
namespace AncientKRF.Harnack
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {g : Form V} {J : V →ₗ[ℝ] V} {D : Data V} {δ ψ : ℝ}

theorem perturbed_scale (D : Data V) (J : V →ₗ[ℝ] V) (g : Form V)
    (δ ψ r : ℝ) (w v : V) :
    perturbed D J g δ ψ (r • w) v = r^2 * perturbed D J g δ ψ w v := by
  simp only [perturbed,Data.pair_shiftM,penalty,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem unit_suffices (pd : ∀ w, w ≠ 0 → 0 < g w w)
    (h : ∀ w v, g w w = 1 → 0 ≤ perturbed D J g δ ψ w v) (w v : V) :
    0 ≤ perturbed D J g δ ψ w v := by
  by_cases hw : w = 0
  · subst w
    simp [perturbed,Data.pair_shiftM,penalty]
  let r := (Real.sqrt (g w w))⁻¹
  have q : 0 < g w w := pd w hw
  have hr : 0 < r := by unfold r; positivity
  have hu : g (r • w) (r • w) = 1 := by
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    rw [← mul_assoc,← pow_two]
    unfold r
    rw [inv_pow,Real.sq_sqrt q.le,inv_mul_cancel₀ q.ne']
  have p := h _ v hu
  rw [perturbed_scale] at p
  exact nonneg_of_mul_nonneg_right p (pow_pos hr 2)

theorem touch_of_unit (pd : ∀ w, w ≠ 0 → 0 < g w w)
    (pos : ∀ w v, g w w = 1 → 0 ≤ perturbed D J g δ ψ w v)
    {w v : V} (z : perturbed D J g δ ψ w v = 0) :
    Touch D J g δ ψ w v := ⟨unit_suffices pd pos,z⟩

end AncientKRF.Harnack
