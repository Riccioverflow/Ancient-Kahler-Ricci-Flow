import KRFSphere.CauchyPole
import Mathlib.Analysis.Complex.RealDeriv

/-! # Transformation rules for the Dolbeault operator on the two charts -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

open Complex

theorem anti_scalar (D : ℂ →L[ℝ] F) (a : ℂ) :
    D a + I • D (a * I) = conj a • (D 1 + I • D I) := by
  let L : ℂ →ₗ[ℝ] F :=
    { toFun := fun z => D (conj z) + I • D (conj z * I)
      map_add' := by
        intro x y
        simp only [map_add,add_mul,smul_add]
        abel
      map_smul' := by
        intro r z
        have e : conj (r • z) = r • conj z := by simp [Complex.real_smul]
        rw [e,smul_mul_assoc,map_smul,map_smul,smul_comm I r,RingHom.id_apply,smul_add] }
  have h : L I = I • L 1 := by
    change D (conj I) + I • D (conj I * I) =
      I • (D (conj 1) + I • D (conj 1 * I))
    rw [conj_I,neg_mul,I_mul_I,neg_neg,map_neg,map_one (starRingEnd ℂ),one_mul,smul_add,
      smul_smul,I_mul_I,neg_one_smul,add_comm]
  have h' := real_linearMap_map_smul_complex h (conj a) 1
  rw [smul_eq_mul,mul_one] at h'
  change D (conj (conj a)) + I • D (conj (conj a) * I) =
    conj a • (D (conj 1) + I • D (conj 1 * I)) at h'
  rwa [starRingEnd_self_apply,map_one (starRingEnd ℂ),one_mul] at h'

theorem dbar_comp {w : ℂ → ℂ} {z a : ℂ} (hw : HasDerivAt w a z)
    (hf : DifferentiableAt ℝ f (w z)) :
    dbar (f ∘ w) z = conj a • dbar f (w z) := by
  have h (b : ℂ) : fderiv ℝ (f ∘ w) z b = fderiv ℝ f (w z) (a*b) := by
    rw [fderiv_comp z hf hw.complexToReal_fderiv.differentiableAt,
      hw.complexToReal_fderiv.fderiv]
    rfl
  rw [dbar,h,h,mul_one,anti_scalar,smul_comm (1 / 2 : ℝ)]
  rfl

theorem dbar_smul {w : ℂ → ℂ} {z : ℂ} (hw : DifferentiableAt ℂ w z)
    (hf : DifferentiableAt ℝ f z) : dbar (w • f) z = w z • dbar f z := by
  obtain ⟨hd,he⟩ := differentiableAt_complex_iff_differentiableAt_real.mp hw
  rw [dbar,dbar,fderiv_smul hd hf]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,he,smul_add]
  rw [smul_comm I (w z),smul_eq_mul I,← mul_smul I (I * _),← mul_assoc,I_mul_I,neg_one_mul,
    neg_smul,smul_comm (w z) (1/2:ℝ),smul_comm (w z) (1/2:ℝ)]
  simp only [smul_neg]
  abel

theorem dbar_add {g : ℂ → F} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (f + g) z = dbar f z + dbar g z := by
  simp only [dbar,fderiv_add hf hg,add_apply,smul_add]
  abel

end AncientKRF.Sphere.Dolbeault
end
