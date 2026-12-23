import KRFSphere.DbarSchauder

/-! # Controlling the full plane from the two fixed disks -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

variable {x y s : ℂ} {R M : ℝ}


def DiskBound {G : Type*} [NormedAddCommGroup G] (f : ℂ → G) (K : ℝ) : Prop :=
  (∀ z, ‖z‖ ≤ 4 → ‖f z‖ ≤ K) ∧
  ∀ x y, ‖x‖ ≤ 4 → ‖y‖ ≤ 4 → ‖f y - f x‖ ≤ K * Real.sqrt ‖y-x‖

def normalForm := formWeight (fun _ => 1)

theorem recip_basic (hx : 1 ≤ ‖x‖) : x ≠ 0 ∧ ‖x⁻¹‖ ≤ 1 ∧
    ‖invChart x‖ ≤ 4 ∧ ‖normalForm x‖ ≤ 4 := by
  have hp := zero_lt_one.trans_le hx
  refine ⟨norm_pos_iff.mp hp,by rw [norm_inv]; exact inv_le_one_of_one_le₀ hx,?_,?_⟩
  · rw [invChart,norm_div,div_le_iff₀ hp]
    norm_num
    linarith
  simp only [normalForm,formWeight,one_mul,Complex.norm_conj,norm_neg,norm_div,norm_pow]
  rw [div_le_iff₀ (by positivity)]
  norm_num
  nlinarith

theorem recip_lip (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    ‖invChart y - invChart x‖ ≤ 4*‖y-x‖ ∧ ‖normalForm y - normalForm x‖ ≤ 8*‖y-x‖ := by
  obtain ⟨hx',hx₀,_⟩ := recip_basic hx
  obtain ⟨hy',hy₀,_⟩ := recip_basic hy
  have h : ‖y⁻¹-x⁻¹‖ ≤ ‖y-x‖ := by
    rw [← dist_eq_norm,dist_inv_inv₀ hy' hx',dist_eq_norm]
    exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hy hx)
  constructor
  · rw [invChart,invChart,div_eq_mul_inv,div_eq_mul_inv,← mul_sub,norm_mul]
    norm_num
    linarith
  have h' : ‖y⁻¹+x⁻¹‖ ≤ 2 := by linarith [norm_add_le y⁻¹ x⁻¹]
  have he (z : ℂ) : normalForm z = conj ((-4)*(z⁻¹)^2) := by
    simp only [normalForm,formWeight,one_mul,neg_mul,inv_pow,div_eq_mul_inv]
  rw [he,he,← map_sub,Complex.norm_conj,← mul_sub,
    sq_sub_sq,norm_mul,norm_mul]
  norm_num
  nlinarith [mul_le_mul h' h (norm_nonneg _) (by norm_num)]

end AncientKRF.Sphere.Dolbeault
end
