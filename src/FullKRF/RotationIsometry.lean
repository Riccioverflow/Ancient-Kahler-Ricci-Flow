import FullKRF.Rotate
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-! # Exponentials of skew endomorphisms preserve the original bilinear form -/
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

open NormedSpace

theorem rotate_preserves (ha : Skew B A) (x y : V) :
    B (rotate A x) (rotate A y) = B x y := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let L := LinearMap.toContinuousLinearMap A
  let u (v : V) (t : ℝ) := exp (t • L) v
  have hd (v : V) (t : ℝ) : HasDerivAt (u v) (A (u v t)) t := by
    have h := (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t v)
    simpa only [map_zero,add_zero,zero_add] using! h
  let f (t : ℝ) := B (u x t) (u y t)
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    have h := B.toContinuousBilinearMap.hasDerivAt_of_bilinear (fun _ => hd x t) (fun _ => hd y t)
    change HasDerivAt f (B (u x t) (A (u y t)) + B (A (u x t)) (u y t)) t at h
    rwa [ha,add_neg_cancel] at h
  have h := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
    (fun t => (hf t).deriv) 1 0
  simpa only [f,u,one_smul,zero_smul,exp_zero,one_apply_eq_self] using! h

end Rigidity

end Paper
end AncientKRF
end
