import FullKRF.SimonsTransitive

/-! # Similarity on a minimal subspace for the mixed and diagonal blocks -/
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

def ConformalOn (P A : EndV) : Prop :=
  ∃ r : ℝ, ∀ ⦃x y : V⦄, P x = x → P y = y → ⟪A x,A y⟫ = r * ⟪x,y⟫

theorem Across.conformal (ha : Across H P A) (hs : System H)
    (hp : MinimalProjection H P) : ConformalOn P A := by
  let C := P * A - A * P
  have hc : Jordan H C := hp.good.act hs ha.mem
  have he (v : V) (hv : P v = v) : C v = -A v := by
    simp only [C,LinearMap.sub_apply,mul_apply_eq_comp,ha.zero hv,hv,zero_sub]
  obtain ⟨r,hr⟩ := hp.compression hs (hc.square hs)
  refine ⟨r,fun x y hx hy => ?_⟩
  have hh := LinearMap.congr_fun hr y
  simp only [mul_apply_eq_comp,LinearMap.smul_apply,hy] at hh
  calc
    _ = ⟪C x,C y⟫ := by rw [he x hx,he y hy,inner_neg_left,inner_neg_right,neg_neg]
    _ = ⟪P x,C (C y)⟫ := by rw [hc.symm,hx]
    _ = _ := by rw [hp.good.symm,hh,real_inner_smul_right]

theorem Inside.conformal (ha : Inside H P A) (hs : Transitive H)
    (hp : MinimalProjection H P) (hn : P ≠ 1) : ConformalOn P A := by
  obtain ⟨x,hx,hx'⟩ := hp.vector
  obtain ⟨y,hy,hy'⟩ := hp.outside hn
  obtain ⟨B,hB,he⟩ := hs.across hp hx hy hx'
  obtain ⟨r,hr⟩ := hB.conformal hs.toSystem hp
  have hr' : r ≠ 0 := by
    intro hh
    have hu := hr hx hx
    rw [hh,zero_mul,he] at hu
    exact hy' (inner_self_eq_zero.mp hu)
  obtain ⟨s,ht⟩ := (hB.bracket ha hs.toSystem).conformal hs.toSystem hp
  refine ⟨s/r,fun u v hu hv => ?_⟩
  have hh := ht hu hv
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,ha.kill (hB.zero hu),ha.kill (hB.zero hv),
    sub_zero,hr (ha.out u) (ha.out v)] at hh
  field_simp
  linarith only [hh]

theorem Inside.square (ha : Inside H P A) (hs : Transitive H)
    (hp : MinimalProjection H P) (hn : P ≠ 1) :
    ∃ r : ℝ, ∀ z : V, A (A z) = r • P z := by
  obtain ⟨r,hr⟩ := ha.conformal hs hp hn
  refine ⟨-r,fun z => ?_⟩
  apply ext_inner_right ℝ
  intro w
  have hh := hr (hp.proj z) (hp.proj w)
  rw [ha.src,ha.src,← hp.good.symm,hp.proj] at hh
  rw [hs.skew ha.mem,hh,real_inner_smul_left,neg_mul]

end AncientKRF.Paper.Simons
end
