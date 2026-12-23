import FullKRF.SimonsContraction

/-! # The Ricci endomorphism preserves the curvature algebra by anticommutators -/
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

variable {ι : Type*} [Fintype ι]

theorem Curvature.ric_anti (h : Curvature H R) (hs : System H)
    (e : OrthonormalBasis ι ℝ V) (ha : A ∈ H) : ric e R * A + A * ric e R ∈ H := by
  obtain ⟨P,Q,he⟩ := h.expand e
  have hf := he.flip h
  have hm (i : ι × ι) :
      Q i * P i * A + A * (P i * Q i) - Q i * A * P i - P i * A * Q i ∈ H := by
    convert hs.closed (he.right i) (hs.closed (he.left i) ha) using 1
    noncomm_ring
  have hu := H.sum_mem (t := Finset.univ) (fun i _ => hm i)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,he.ric e,hf.ric e] at hu
  have hv := H.add_mem (H.add_mem hu (hf.triple h hs ha e)) (he.triple h hs ha e)
  rwa [sub_add_cancel,sub_add_cancel] at hv

theorem Curvature.ric_central (h : Curvature H R) (e : OrthonormalBasis ι ℝ V)
    (ha : ∀ X ∈ H, X * A = A * X) : ric e R * A = A * ric e R := by
  obtain ⟨P,Q,he⟩ := h.expand e
  rw [← he.ric e,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc,ha _ (he.left i),← mul_assoc,ha _ (he.right i),mul_assoc]

end AncientKRF.Paper.Simons
end
