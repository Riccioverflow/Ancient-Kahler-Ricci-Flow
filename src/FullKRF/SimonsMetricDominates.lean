import FullKRF.SimonsMetricEval

/-! # Domination in the weak PIC₂ cone by an invariant Einstein tensor -/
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

variable [FiniteDimensional ℝ V] {e : OrthonormalBasis ι ℝ V}
local notation "𝔥" => CurvatureTrace.span S
variable (h : System (CurvatureTrace.span S)) (hr : Curvature (CurvatureTrace.span S) S)
    (hi : Invariant S) (he : ric e S = c • (1 : Module.End ℝ V))

include h hr hi he

theorem dominates_twoWeight (hc : 0 < c) (ht : Curvature 𝔥 T) :
    ∃ C : ℝ, ∀ x y z w : V, twoWeight T x y z w ≤ C * twoWeight S x y z w := by
  obtain ⟨P,L,hl⟩ := ht.expand e
  let X (i) : 𝔥 := ⟨P i,hl.left i⟩
  let Y (i) : 𝔥 := ⟨L i,hl.right i⟩
  let b (Z : 𝔥) := h.metric Z Z / (2*c)
  refine ⟨∑ i, (b (X i) + b (Y i))/2,fun x y z w => ?_⟩
  rw [hl.twoWeight_eq,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hx : twoEval (P i) x y z w ^ 2 ≤ b (X i) * twoWeight S x y z w :=
    twoEval_sq h hr hi he hc (X i) x y z w
  have hy : twoEval (L i) x y z w ^ 2 ≤ b (Y i) * twoWeight S x y z w :=
    twoEval_sq h hr hi he hc (Y i) x y z w
  linarith only [hx,hy,sq_nonneg (twoEval (P i) x y z w + twoEval (L i) x y z w)]

open Reaction

theorem dominates_score (hc : 0 < c) (ht : Curvature 𝔥 T) :
    ∃ C : ℝ, weak e (C • S - T) := by
  obtain ⟨C,hC⟩ := dominates_twoWeight h hr hi he hc ht
  refine ⟨C,fun p _ => ?_⟩
  rw [map_sub,map_smul,smul_eq_mul,sub_nonneg,twoWeight_score,twoWeight_score]
  rw [mul_add]
  exact add_le_add (hC _ _ _ _) (hC _ _ _ _)

end AncientKRF.Paper.Simons
end
