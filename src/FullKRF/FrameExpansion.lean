import FullKRF.StrictExpansion
import FullKRF.FrameChange
import FullKRF.OrbitSlice

/-! # Differential of a change of frame applied to a moving tensor -/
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

open TensorNorm
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a k b : P → Module.End ℝ V}

theorem Expansion.box_rule [FiniteDimensional ℝ W]
    {g d : P → Module.End ℝ W}
    (ha : Expansion a 1 (fun t => -k t)) (hg : Expansion g 1 d) :
    Expansion (fun t => box (a t) (g t)) 1 (fun t => lift (k t) (d t)) := by
  simpa only [box_one,box_deriv] using ha.bilinear hg box

theorem Expansion.transform_rule {r v : P → Operator V}
    (ha : Expansion a 1 k) (hb : Expansion b 1 (fun t => -k t)) (hr : Expansion r R v) :
    Expansion (fun t => transform (a t) (b t) (r t)) R
      (fun t => deriv (k t) R + v t) := by
  have hh := hb.box_rule (hb.box_rule (hb.box_rule ha))
  let D : Module.End ℝ (Operator V) →ₗ[ℝ] Operator V →ₗ[ℝ] Operator V := LinearMap.id
  have hm := hh.bilinear hr D
  simpa only [D,LinearMap.id_apply,one_apply_eq_self,deriv_lift,transform] using hm

end Rigidity

end Paper
end AncientKRF
end
