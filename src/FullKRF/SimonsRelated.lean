import FullKRF.SimonsPairMetric

/-! # A linear relation extending a quarter turn from a minimal two-plane -/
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

def Related (H : Submodule ℝ EndV) (x y z w : V) :=
  ∃ (a : ℝ) (A : EndV), A ∈ H ∧ z = a • x + A x ∧ w = a • y + A y

theorem Related.add {u v : V} (h : Related H x y z w) (h' : Related H x y u v) :
    Related H x y (z + u) (w + v) := by
  obtain ⟨a,A,ha,rfl,rfl⟩ := h
  obtain ⟨b,B,hb,rfl,rfl⟩ := h'
  exact ⟨a+b,A+B,H.add_mem ha hb,by rw [add_smul,LinearMap.add_apply]; abel,
    by rw [add_smul,LinearMap.add_apply]; abel⟩

theorem Related.smul (h : Related H x y z w) (r : ℝ) : Related H x y (r • z) (r • w) := by
  obtain ⟨a,A,ha,rfl,rfl⟩ := h
  exact ⟨r*a,r • A,H.smul_mem r ha,by rw [smul_add,smul_smul]; rfl,
    by rw [smul_add,smul_smul]; rfl⟩

theorem Pair.total (h : Pair P x y) (hs : Transitive H) (v : V) :
    ∃ w, Related H x y v w := by
  have hv : ⟪x,v - ⟪x,v⟫ • x⟫ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,h.first,mul_one,sub_self]
  obtain ⟨A,ha,he⟩ := hs.hit (unit_ne_zero h.first) hv
  exact ⟨_,⟪x,v⟫,A,ha,by rw [he]; abel,rfl⟩

variable [FiniteDimensional ℝ V]

theorem Pair.preserve (h : Pair P x y) (hs : System H)
    (hp : MinimalProjection H P) (hv : Related H x y z w) :
    ⟪z,z⟫ = ⟪w,w⟫ ∧ ⟪z,w⟫ = 0 := by
  obtain ⟨a,A,ha,rfl,rfl⟩ := hv
  obtain ⟨he,hh⟩ := h.metric hs hp ha
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hs.skew ha x x,hs.skew ha y y,hs.skew ha x y,h.first,h.second,h.perp,hs.diagonal ha]
  constructor <;> linarith

theorem Pair.unique (h : Pair P x y) (hs : System H) (hp : MinimalProjection H P)
    {v : V} (h₁ : Related H x y z w) (h₂ : Related H x y z v) : w = v := by
  have hh := (h.preserve hs hp (h₁.add (h₂.smul (-1)))).1
  simp only [neg_one_smul,add_neg_cancel,inner_zero_left,← sub_eq_add_neg] at hh
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hh.symm)

end AncientKRF.Paper.Simons
end
