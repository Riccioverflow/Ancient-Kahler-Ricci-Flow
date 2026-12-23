import KRFRank.ConjugateCurve

/-! # Transporting operators whose images are contained in a complex line -/
noncomputable section
open scoped ContDiff Topology
open Set Filter
namespace AncientKRF.Holonomy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false

local notation "EndV" => V →L[ℝ] V
local notation "df" => fderiv ℝ
variable {L : Submodule ℝ (V →L[ℝ] V)} {d r : ℕ} {P Q : V → V}

local notation "Form" => V →L[ℝ] V →L[ℝ] ℝ
variable {G : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] V} {x u y : V}

open NormedSpace
variable {A B : V →L[ℝ] V}

def LineRange (J B : EndV) : Prop :=
  ∃ y, ∀ z, ∃ a b : ℝ, B z = a • y + b • J y

omit [FiniteDimensional ℝ V] in
theorem lineMap_range (G : Form) (J : EndV) (x y : V) : LineRange J (lineMap G J x y) :=
  ⟨y,fun z => ⟨G x z,G (J x) z,rfl⟩⟩

omit [FiniteDimensional ℝ V] in
theorem LineRange.mem {W : Submodule ℝ V} (h : LineRange J B)
    (hs : ∀ z, J (J z) = -z) (hu : B u ≠ 0) (h₁ : B u ∈ W) (h₂ : J (B u) ∈ W) (v : V) :
    B v ∈ W := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨a,b,hab⟩ := hz u
  obtain ⟨c,d,hcd⟩ := hz v
  have hn : a^2 + b^2 ≠ 0 := by
    intro h₀
    apply hu
    rw [hab,show a = 0 by nlinarith [sq_nonneg b],show b = 0 by nlinarith [sq_nonneg a]]
    simp
  have hj := congrArg J hab
  rw [map_add,map_smul,map_smul,hs] at hj
  have he : (a^2 + b^2) • B v =
      (c*a + d*b) • B u + (d*a - c*b) • J (B u) := by
    rw [hj,hab,hcd]
    module
  rw [← W.smul_mem_iff hn,he]
  exact W.add_mem (W.smul_mem _ h₁) (W.smul_mem _ h₂)

omit [FiniteDimensional ℝ V] in
theorem LineRange.conjugate (h : LineRange J B) (hj : ComplexLinear L J)
    (ha : A ∈ L) (t : ℝ) : LineRange J (exp (t • A) * B * exp (t • -A)) := by
  have he : Commute (t • A) J := by
    change (t • A) * J = J * (t • A)
    ext z
    change t • A (J z) = J (t • A z)
    rw [hj A ha,map_smul]
  obtain ⟨y,hy⟩ := h
  refine ⟨exp (t • A) y,fun z => ?_⟩
  obtain ⟨a,b,hab⟩ := hy (exp (t • -A) z)
  refine ⟨a,b,?_⟩
  change exp (t • A) (B (exp (t • -A) z)) = _
  rw [hab,map_add,map_smul,map_smul]
  have hh : exp (t • A) (J y) = J (exp (t • A) y) :=
    DFunLike.congr_fun he.exp_left.eq y
  rw [hh]

theorem LineRange.variation (h : LineRange J B) (hj : ComplexLinear L J)
    (hl : CommutatorClosed L) (ha : A ∈ L) (hb : B ∈ L) :
    ∃ C : ℝ → EndV, C 0 = B ∧ (∀ t, C t ∈ L ∧ LineRange J (C t)) ∧
      HasDerivAt C (A * B - B * A) 0 := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  refine ⟨fun t => exp (t • A) * B * exp (t • -A),by simp,
    fun t => ⟨hl.conjugate ha hb t,h.conjugate hj ha t⟩,?_⟩
  have hd := ((hasDerivAt_exp_smul_const A (0:ℝ)).mul_const B).mul
    (hasDerivAt_exp_smul_const (-A) (0:ℝ))
  simp only [zero_smul,exp_zero,one_mul,mul_one,mul_neg,← sub_eq_add_neg] at hd
  exact hd

end AncientKRF.Holonomy
end
