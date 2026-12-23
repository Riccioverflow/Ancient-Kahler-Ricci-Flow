import FullKRF.SimonsRicci

/-! # A pointwise contracted Bianchi argument for scalar Ricci derivatives -/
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


variable {D : V → Rigidity.Operator V} {ι : Type*} [Fintype ι]

structure Jet (H : Submodule ℝ EndV) (D : V → 𝓡) : Prop where
  good : ∀ x, Curvature H (D x)
  cyclic : ∀ x y z, D x y z + D y z x + D z x y = 0

theorem Jet.trace (h : Jet H D) (e : OrthonormalBasis ι ℝ V) (x y : V) :
    ric e (D x) y - ric e (D y) x + ∑ i, D (e i) x y (e i) = 0 := by
  rw [ric_apply,ric_apply,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  have he := DFunLike.congr_fun (h.cyclic x y (e i)) (e i)
  rwa [LinearMap.add_apply,LinearMap.add_apply,(h.good y).alt (e i) x,
    LinearMap.neg_apply,LinearMap.zero_apply,← sub_eq_add_neg] at he

theorem Jet.contract (h : Jet H D) (hs : System H) (e : OrthonormalBasis ι ℝ V) (x : V) :
    (∑ i, ⟪ric e (D x) (e i),e i⟫) = 2 * (∑ i, ⟪ric e (D (e i)) x,e i⟫) := by
  have he (i) := congrArg (fun v => ⟪v,e i⟫) (h.trace e x (e i))
  have hh (i) : ⟪ric e (D x) (e i),e i⟫ =
      ⟪ric e (D (e i)) x,e i⟫ + ∑ j, ⟪D (e j) x (e i) (e i),e j⟫ := by
    have ht := he i
    have hb (j) : ⟪D (e j) x (e i) (e j),e i⟫ =
        -⟪D (e j) x (e i) (e i),e j⟫ := by
      rw [hs.skew ((h.good _).mem x _),real_inner_comm (D (e j) x (e i) (e i))]
    simp only [inner_add_left,inner_sub_left,inner_zero_left,sum_inner,hb,
      Finset.sum_neg_distrib] at ht
    linarith only [ht]
  simp_rw [hh]
  rw [Finset.sum_add_distrib,two_mul]
  congr 1
  rw [Finset.sum_comm]
  simp only [ric_apply,sum_inner]

theorem Jet.ric_vanish [DecidableEq ι] (h : Jet H D) (hs : System H)
    (e : OrthonormalBasis ι ℝ V) (hd : Fintype.card ι ≠ 2)
    (hc : ∀ x, ∃ c : ℝ, ∀ y, ric e (D x) y = c • y) (k : ι) (v : V) :
    ric e (D (e k)) v = 0 := by
  choose c hC using hc
  have he := h.contract hs e (e k)
  have ho := orthonormal_iff_ite.mp e.orthonormal
  simp [hC,real_inner_smul_left,ho] at he
  have hz : c (e k) = 0 := he.resolve_left (by exact_mod_cast hd)
  rw [hC,hz,zero_smul]


end AncientKRF.Paper.Simons
end
