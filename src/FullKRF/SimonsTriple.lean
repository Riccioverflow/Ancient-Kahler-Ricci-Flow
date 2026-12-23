import FullKRF.SimonsComparison

/-! # Positive curvature and Bianchi bound the dimension of a proper minimal projection -/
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

variable [FiniteDimensional ℝ V] {P : Module.End ℝ V}

/-- The cyclic curvature identity forbids an orthogonal triple in a
proper minimal range. -/
theorem MinimalProjection.no_three (hp : MinimalProjection H P) (hn : P ≠ 1)
    (hs : Transitive H) (hr : Curvature H R) (hk : SectionPositive R)
    (hx : P x = x) (hy : P y = y) (hz : P z = z)
    (hx' : x ≠ 0) (hy' : y ≠ 0) (hz' : z ≠ 0)
    (hxy : ⟪x,y⟫ = 0) (hxz : ⟪x,z⟫ = 0) (hyz : ⟪y,z⟫ = 0)
    (ey : ⟪x,x⟫ = ⟪y,y⟫) (ez : ⟪x,x⟫ = ⟪z,z⟫) : False := by
  obtain ⟨A,ha,ha'⟩ := hs.inside hp hx hy hx' hxy
  obtain ⟨B,hb,hb'⟩ := hs.inside hp hx hz hx' hxz
  have hh := ha.pair_zero hb hs hp hn hx hx' (by rw [ha',hb',hyz]) x
  rw [hb',ha'] at hh
  have hv := eq_neg_of_add_eq_zero_right hh
  have hsq := ha.unit_square hs hp hn hx hx' (by rw [ha']; exact ey)
  have hu : A y = -x := by rw [← ha',hsq,hx]
  have h₁ (L) (hl : L ∈ H) : ⟪L z,A z⟫ = ⟪L x,y⟫ := by
    rw [ha.comparison hs hp hn hl hz hx ez.symm,ha']
  have h₂ (L) (hl : L ∈ H) : ⟪L y,A z⟫ = -⟪L x,z⟫ := by
    have h := hb.comparison hs hp hn hl hy hx ey.symm
    rw [hv,inner_neg_right,hb'] at h
    exact neg_eq_iff_eq_neg.mp h
  have h₃ (L) (hl : L ∈ H) : ⟪L x,A z⟫ = ⟪L y,z⟫ := by
    have h := (ha.bracket hb hs.toSystem).comparison hs hp hn hl hx hy ey
    simp only [LinearMap.sub_apply,mul_apply_eq_comp,ha',hb',hu,hv,map_neg,hsq,hz,
      inner_sub_right,inner_neg_right] at h
    linarith only [h]
  have he := congrArg (fun v => ⟪v,A z⟫) (hr.cyclic x y z)
  simp only [inner_add_left,inner_zero_left,h₁ _ (hr.mem x y),h₃ _ (hr.mem y z),
    h₂ _ (hr.mem z x)] at he
  rw [hr.alt z x,LinearMap.neg_apply,inner_neg_left,neg_neg] at he
  linarith only [he,hk x y hx' hy' hxy,hk x z hx' hz' hxz,hk y z hy' hz' hyz]

end AncientKRF.Paper.Simons
end
