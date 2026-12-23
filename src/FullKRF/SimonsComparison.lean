import FullKRF.SimonsConformal

/-! # The products of rotations on a minimal range are controlled by their action on a single vector -/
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

variable {P : Module.End ℝ V}

theorem Inside.add (ha : Inside H P A) (hb : Inside H P B) : Inside H P (A+B) := by
  refine ⟨H.add_mem ha.mem hb.mem,?_,?_⟩ <;> intro v
  · rw [LinearMap.add_apply,map_add,ha.out,hb.out]
  rw [LinearMap.add_apply,ha.src,hb.src]; rfl

variable [FiniteDimensional ℝ V]

theorem Inside.comparison (ha : Inside H P A) (hs : Transitive H)
    (hp : MinimalProjection H P) (hn : P ≠ 1) (hb : B ∈ H)
    (hx : P x = x) (hy : P y = y) (he : ⟪x,x⟫ = ⟪y,y⟫) :
    ⟪B x,A x⟫ = ⟪B y,A y⟫ := by
  have hd (L : EndV) (hl : Inside H P L) : ⟪L x,L x⟫ = ⟪L y,L y⟫ := by
    obtain ⟨r,hr⟩ := hl.conformal hs hp hn
    rw [hr hx hx,hr hy hy,he]
  have h₁ := hd _ (ha.add (hp.inside hb))
  have h₂ := hd _ (hp.inside hb)
  simp only [LinearMap.add_apply,mul_apply_eq_comp,hx,hy,inner_add_left,inner_add_right,
    real_inner_comm (P (B x)) (A x),real_inner_comm (P (B y)) (A y)] at h₁ h₂
  rw [hp.good.symm (B x) (A x),ha.out,hp.good.symm (B y) (A y),ha.out] at h₁
  linarith only [h₁,h₂,hd _ ha]

theorem Inside.unit_square (ha : Inside H P A) (hs : Transitive H)
    (hp : MinimalProjection H P) (hn : P ≠ 1)
    (hx : P x = x) (hx' : x ≠ 0) (he : ⟪x,x⟫ = ⟪A x,A x⟫) (z : V) :
    A (A z) = -P z := by
  obtain ⟨r,hr⟩ := ha.square hs hp hn
  have hh := hs.skew ha.mem (A x) x
  rw [hr,hx,real_inner_smul_left,← he] at hh
  have h₀ : r = -1 := mul_right_cancel₀ (real_inner_self_pos.mpr hx').ne'
    (hh.trans (neg_one_mul _).symm)
  rw [hr,h₀,neg_one_smul]

theorem Inside.pair_zero (ha : Inside H P A) (hb : Inside H P B) (hs : Transitive H)
    (hp : MinimalProjection H P) (hn : P ≠ 1)
    (hx : P x = x) (hx' : x ≠ 0) (he : ⟪A x,B x⟫ = 0) (z : V) :
    A (B z) + B (A z) = 0 := by
  obtain ⟨a,h₁⟩ := ha.square hs hp hn
  obtain ⟨b,h₂⟩ := hb.square hs hp hn
  obtain ⟨c,h₃⟩ := (ha.add hb).square hs hp hn
  have hm (v) : A (B v) + B (A v) = (c-a-b) • P v := by
    have h := h₃ v
    simp only [LinearMap.add_apply,map_add,h₁,h₂] at h
    rw [sub_smul,sub_smul,← h]
    abel
  have hh := congrArg (fun v => ⟪v,x⟫) (hm x)
  simp only [inner_add_left,hs.skew ha.mem (B x) x,hs.skew hb.mem (A x) x,
    real_inner_comm (A x) (B x),he,neg_zero,add_zero,real_inner_smul_left,hx] at hh
  rw [hm,(mul_eq_zero.mp hh.symm).resolve_right (real_inner_self_pos.mpr hx').ne',zero_smul]

end AncientKRF.Paper.Simons
end
