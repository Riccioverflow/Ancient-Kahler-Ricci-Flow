import KRFSphere.Nonlinear

/-! # Normal component of the almost-complex invariance equation -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

open Complex
variable {p : ℂ →L[ℝ] F}

abbrev Space (F : Type*) := ℂ × F

abbrev Operator (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :=
  Space F →L[ℝ] Space F

abbrev StructureMap (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :=
  Space F → Operator F

variable {K : Operator F} {J : StructureMap F}

/-- The standard complex structure in product coordinates. -/
def standard : Operator F := I • ContinuousLinearMap.id ℝ (Space F)

def liftGraph (p : ℂ →L[ℝ] F) : ℂ →L[ℝ] Space F :=
  (ContinuousLinearMap.id ℝ ℂ).prod p

def normal (p : ℂ →L[ℝ] F) : Space F →L[ℝ] F :=
  ContinuousLinearMap.snd ℝ ℂ F - p.comp (ContinuousLinearMap.fst ℝ ℂ F)

def residual (K : Operator F) (p : ℂ →L[ℝ] F) : ℂ →L[ℝ] F :=
  (normal p).comp (K.comp (liftGraph p))

theorem residual_apply (K : Operator F) (p : ℂ →L[ℝ] F) (a : ℂ) :
    residual K p a = (K (a,p a)).2 - p (K (a,p a)).1 := rfl

def anti (p : ℂ →L[ℝ] F) : F := p 1 + I • p I

/-- Project the normal error onto its anti-complex-linear part. -/
def equation (J : StructureMap F) (a : ℂ × Jet F) : F :=
  (1/4:ℝ) • (I • anti (residual (J (a.1,a.2.1) - standard) a.2.2))

theorem residual_sub (K L : Operator F) (p : ℂ →L[ℝ] F) :
    residual (K-L) p = residual K p - residual L p := by
  ext a
  change normal p (K (liftGraph p a) - L (liftGraph p a)) = _
  rw [map_sub]
  rfl

theorem anti_standard (p : ℂ →L[ℝ] F) :
    I • anti (residual standard p) = -((2:ℝ) • anti p) := by
  have h (a : ℂ) : residual standard p a = I • p a - p (I*a) := rfl
  rw [anti,anti,h,h,I_mul_I,mul_one,map_neg,sub_neg_eq_add,smul_add,smul_smul,
    I_mul_I,neg_one_smul,smul_add,smul_sub,smul_smul,I_mul_I,neg_one_smul,
    two_smul,two_smul]
  abel

theorem anti_zero (J : StructureMap F) (f : ℂ → F) {z : ℂ}
    (he : dbar f z = rhs (equation J) f z) :
    anti (residual (J (z,f z)) (fderiv ℝ f z)) = 0 := by
  let P := fderiv ℝ f z
  let L := J (z,f z)
  change (1/2:ℝ) • anti P = (1/4:ℝ) • (I • anti (residual (L-standard) P)) at he
  have ha (a b : ℂ →L[ℝ] F) : anti (a-b) = anti a - anti b := by
    rw [anti,anti,anti,sub_apply,sub_apply,smul_sub,sub_add_sub_comm]
  rw [residual_sub,ha,smul_sub,anti_standard,sub_neg_eq_add,smul_add,smul_smul,
    show (1/4:ℝ)*2 = 1/2 by norm_num] at he
  have hz : (1/4:ℝ) • (I • anti (residual L P)) = 0 := by
    exact add_right_cancel (he.symm.trans (zero_add _).symm)
  exact (smul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by norm_num))).resolve_left I_ne_zero

end AncientKRF.Sphere.Dolbeault
end
