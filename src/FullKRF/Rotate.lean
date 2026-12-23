import FullKRF.StrictExpansion
import FullKRF.SymmetricTransport
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Exponentiating a finite dimensional endomorphism and differentiating at the identity -/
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

open TensorNorm NormedSpace

def expEnd (A : Module.End ℝ V) : Module.End ℝ V :=
  (exp (LinearMap.toContinuousLinearMap A)).toLinearMap

def rotate (A : Module.End ℝ V) : V ≃ₗ[ℝ] V where
  toLinearMap := expEnd A
  invFun := expEnd (-A)
  left_inv x := by
    let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
    let : NormedAlgebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
    change (exp (LinearMap.toContinuousLinearMap (-A)) * exp (LinearMap.toContinuousLinearMap A)) x = x
    rw [map_neg,← exp_add_of_commute (Commute.refl _).neg_left,neg_add_cancel,exp_zero]
    rfl
  right_inv x := by
    let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
    let : NormedAlgebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
    change (exp (LinearMap.toContinuousLinearMap A) * exp (LinearMap.toContinuousLinearMap (-A))) x = x
    rw [map_neg,← exp_add_of_commute (Commute.refl _).neg_right,add_neg_cancel,exp_zero]
    rfl

theorem expansion_expEnd (K : Operator V →ₗ[ℝ] Module.End ℝ V) :
    Expansion (fun t => expEnd (K t)) 1 K := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let L : Operator V →ₗ[ℝ] (V →L[ℝ] V) := LinearMap.toContinuousLinearMap.toLinearMap.comp K
  have hl : HasStrictFDerivAt exp (1 : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V))
      (L.toContinuousLinearMap 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_exp_zero
  have hg : Expansion (fun t => exp (L t)) 1 L := by
    refine ⟨by simp only [map_zero,exp_zero],_,hl.comp 0 L.toContinuousLinearMap.hasStrictFDerivAt,
      fun t => rfl⟩
  exact hg.linear (LinearMap.toContinuousLinearMap.symm.toLinearMap :
    (V →L[ℝ] V) →ₗ[ℝ] Module.End ℝ V)

end Rigidity

end Paper
end AncientKRF
end
