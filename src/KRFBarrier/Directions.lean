import KRFBarrier.UnitContact

/-! # Compact direction parameters in a local trivialization. -/
noncomputable section
namespace AncientKRF.Harnack
open Set Filter Metric
open scoped Topology

variable {V E : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def direction (g : Form V) (e : E →ₗ[ℝ] V) (u : E) : V :=
  (Real.sqrt (g (e u) (e u)))⁻¹ • e u

theorem direction_unit (g : Form V) (e : E →ₗ[ℝ] V)
    (pd : ∀ w, w ≠ 0 → 0 < g w w) (hi : Function.Injective e)
    {u : E} (hu : u ∈ sphere (0:E) 1) : g (direction g e u) (direction g e u) = 1 := by
  have h0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have q := pd _ (fun h => h0 (hi (h.trans (map_zero e).symm)))
  simp only [direction,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [← mul_assoc,← pow_two,inv_pow,Real.sq_sqrt q.le,inv_mul_cancel₀ q.ne']

theorem direction_surjective (g : Form V) (e : E →ₗ[ℝ] V)
    (hs : Function.Surjective e) (w : V) (hw : g w w = 1) :
    ∃ u ∈ sphere (0:E) 1, direction g e u = w := by
  obtain ⟨y,rfl⟩ := hs w
  have hy : y ≠ 0 := by intro h; simp [h] at hw
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hpos.ne']
  · unfold direction
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,hw]
    rw [
      mul_one,← pow_two,Real.sqrt_sq (by positivity),smul_smul,inv_mul_cancel₀ (by positivity),
      one_smul]

theorem direction_ball (g : Form V) (e : E →ₗ[ℝ] V)
    (pd : ∀ w, w ≠ 0 → 0 < g w w) (hs : Function.Surjective e)
    (w z : V) (hw : g w w = 1) {B : ℝ} (hz : g z z ≤ B) :
    ∃ u ∈ sphere (0:E) 1, ∃ r ∈ Icc 0 (Real.sqrt B), r • direction g e u = z := by
  by_cases h0 : z = 0
  · obtain ⟨y,hy,h⟩ := direction_surjective g e hs w hw
    exact ⟨y,hy,0,⟨le_rfl, Real.sqrt_nonneg _⟩, by rw [zero_smul,h0]⟩
  have hp := pd z h0
  let r := Real.sqrt (g z z)
  have hr : 0 < r := Real.sqrt_pos_of_pos hp
  have hu : g (r⁻¹ • z) (r⁻¹ • z) = 1 := by
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    rw [← mul_assoc,← pow_two,inv_pow]
    unfold r
    rw [Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  obtain ⟨u,hU,hv⟩ := direction_surjective g e hs _ hu
  exact ⟨u,hU,r,⟨hr.le,Real.sqrt_le_sqrt hz⟩,by rw [hv,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]⟩

end AncientKRF.Harnack
