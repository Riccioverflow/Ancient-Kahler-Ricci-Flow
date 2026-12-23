import FullKRF.SimonsMetricAd
import Mathlib.Algebra.QuadraticDiscriminant

/-! # Cauchy–Schwarz for the trace form -/
noncomputable section
namespace AncientKRF.Paper.Simons
open Rigidity CurvatureTrace
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "EndV" => Module.End ℝ V
local notation "𝓡" => Rigidity.Operator V
variable {H : Submodule ℝ (Module.End ℝ V)}
    {R T : Rigidity.Operator V} {A B : Module.End ℝ V} {x y z w : V}
    {U : Submodule ℝ (Rigidity.Operator V)} {E : Submodule ℝ V}

open LinearMap
variable {ι : Type*} [Fintype ι] {c : ℝ} {S : Rigidity.Operator V}

theorem System.metric_sq [FiniteDimensional ℝ V] (h : System H) (X Y : H) :
    h.metric X Y ^ 2 ≤ h.metric X X * h.metric Y Y := by
  have hn (r : ℝ) : 0 ≤ h.metric X X * (r*r) + (2*h.metric X Y) * r + h.metric Y Y := by
    have hh := h.metric_nonneg (r • X + Y)
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,h.metric_symm Y X] at hh
    linarith only [hh]
  have hh := discrim_le_zero hn
  unfold discrim at hh
  linarith only [hh]

end AncientKRF.Paper.Simons
end
