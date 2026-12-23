import KRFSphere.GraphEquation

/-! # The graph equation implies invariance of the tangent plane -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

open Complex
variable {p : ℂ →L[ℝ] F} {K : Operator F} {J : StructureMap F}

theorem anti_vanish (h : anti p = 0) (a : ℂ) : p a = a • p 1 := by
  have h₀ : p 1 + I • p I = 0 := h
  have ha := congrArg (fun v : F => I • v) h₀
  simp only [smul_add,smul_smul,I_mul_I,neg_one_smul,smul_zero] at ha
  rw [← sub_eq_add_neg] at ha
  have he : p I = I • p 1 := (sub_eq_zero.mp ha).symm
  have h' := real_linearMap_map_smul_complex (ℓ := p.toLinearMap) he a 1
  rw [smul_eq_mul,mul_one] at h'
  exact h'

theorem normal_bound (hp : ‖p‖ ≤ 1) (v : Space F) :
    ‖normal p v‖ ≤ 2 * ‖v‖ := by
  change ‖v.2 - p v.1‖ ≤ _
  have h : ‖p v.1‖ ≤ ‖v.1‖ := (p.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hp)
  rw [Prod.norm_def]
  linarith [norm_sub_le v.2 (p v.1),le_max_left ‖v.1‖ ‖v.2‖,le_max_right ‖v.1‖ ‖v.2‖]

theorem normal_identity (hK : ∀ w, K (K w) = -w)
    (h : anti (residual K p) = 0) :
    let t := residual K p 1
    let a := (K (1,p 1)).1
    a • t + normal p (K (0,t)) = 0 := by
  let t := residual K p 1
  let a := (K (1,p 1)).1
  have he : liftGraph p a + (0,t) = K (1,p 1) := by
    apply Prod.ext
    · exact add_zero a
    change p a + t = (K (1,p 1)).2
    unfold t
    rw [residual_apply]
    unfold a
    abel
  have h0 : normal p (1,p 1) = 0 := sub_self _
  change a • residual K p 1 + normal p (K (0,t)) = 0
  rw [← anti_vanish h a]
  change normal p (K (liftGraph p a)) + normal p (K (0,t)) = 0
  rw [← map_add,← map_add,he,hK,map_neg,h0,neg_zero]

theorem invariant (hK : ∀ w, K (K w) = -w) (hk : ‖K - standard‖ ≤ 1/2)
    (hp : ‖p‖ ≤ 1) (h : anti (residual K p) = 0) (b : ℂ) :
    residual K p b = 0 := by
  let t := residual K p 1
  let a := (K (1,p 1)).1
  have hu (w : Space F) : ‖(K-standard : Operator F) w‖ ≤ 1/2 * ‖w‖ :=
    ((K-standard : Operator F).le_opNorm _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  have ha : ‖a-I‖ ≤ 1/2 := by
    have h₁ : ‖p 1‖ ≤ 1 := (p.le_opNorm _).trans (by simpa using hp)
    have h₂ := hu (1,p 1)
    rw [Prod.norm_def,Prod.norm_def,norm_one,max_eq_left h₁,mul_one] at h₂
    have h₃ := (max_le_iff.mp h₂).1
    change ‖a-I*1‖ ≤ 1/2 at h₃
    rwa [mul_one] at h₃
  have he : a • t + normal p (K (0,t)) = 0 := normal_identity hK h
  have hv : normal p ((K-standard : Operator F) (0,t)) = -((a+I) • t) := by
    rw [sub_apply,map_sub,eq_neg_of_add_eq_zero_right he,add_smul]
    have hz : normal p (standard (0,t)) = I • t := by
      change I • t - p (I * (0:ℂ)) = I • t
      rw [mul_zero,map_zero,sub_zero]
    rw [hz]
    abel
  have hc := (normal_bound hp _).trans
    (mul_le_mul_of_nonneg_left (hu (0,t)) (by norm_num : (0:ℝ) ≤ 2))
  rw [hv,norm_neg,norm_smul,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at hc
  have hl : 3/2 ≤ ‖a+I‖ := by
    have h₂ := norm_sub_norm_le (I+I) (a+I)
    rw [add_sub_add_right_eq_sub,norm_sub_rev,← two_smul ℝ I,norm_smul,norm_I,mul_one] at h₂
    norm_num at h₂
    linarith
  have ht : t = 0 := norm_eq_zero.mp (by
    linarith [mul_le_mul_of_nonneg_right hl (norm_nonneg t),norm_nonneg t])
  rw [anti_vanish h b,show residual K p 1 = 0 from ht,smul_zero]

end AncientKRF.Sphere.Dolbeault
end
