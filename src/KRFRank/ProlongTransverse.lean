import KRFRank.ProlongPeak
import KRFRank.ProlongVariation

/-! # Cancellation of the holomorphic second derivative in transverse directions -/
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

def ComplexLinear (L : Submodule ℝ EndV) (J : EndV) : Prop :=
  ∀ A ∈ L, ∀ v, A (J v) = J (A v)

theorem Prolong.paired_second (h : Prolong L d P) (hj : ComplexLinear L J)
    (m : Hermitian G J) (x u : V) :
    df (df P) x (J u) (J u) = -df (df P) x u u := by
  rw [hj _ (h.second_mem x _) u,h.symm x (J u) u,hj _ (h.second_mem x _) u,m.square]

theorem Peak.transverse (a : Peak G d P x) (h : Prolong L d P)
    (hj : ComplexLinear L J) (m : Hermitian G J) (hu : G x u = 0) (hv : G (J x) u = 0) :
    G (df P x u) (df P x u) ≤ ((d:ℝ)+1) * G u u := by
  have he (z) : G (P z) (P z) ≤ G (P x) (P x) * (G z z)^(d+1) := by
    rw [a.value,one_mul]
    exact a.bound z
  have hm : G x (J u) = 0 := by
    rw [← m.orth x (J u),m.square,map_neg,hv,neg_zero]
  have h₁ := h.estimate m.symm a.unit he hu
  have h₂ := h.estimate m.symm a.unit he hm
  rw [a.value,one_mul] at h₁
  rw [a.value,one_mul,hj _ (h.mem x) u,m.orth,m.orth,h.paired_second hj m,map_neg] at h₂
  linarith only [h₁,h₂]

def transversePart (G : Form) (J : EndV) (x z : V) : V :=
  z - G x z • x - G (J x) z • J x

omit [FiniteDimensional ℝ V] in
theorem Hermitian.skew_self (m : Hermitian G J) (x : V) : G x (J x) = 0 := by
  have hh := m.orth x (J x)
  rw [m.square,map_neg,m.symm (J x) x] at hh
  linarith only [hh]

omit [FiniteDimensional ℝ V] in
theorem Hermitian.transverse (m : Hermitian G J) (hx : G x x = 1) (z : V) :
    let w := transversePart G J x z
    G x w = 0 ∧ G (J x) w = 0 ∧ G w w ≤ G z z := by
  have hu : G x (transversePart G J x z) = 0 := by
    simp [transversePart,m.skew_self,hx]
  have hv : G (J x) (transversePart G J x z) = 0 := by
    simp [transversePart,m.symm (J x) x,m.skew_self,m.orth,hx]
  refine ⟨hu,hv,?_⟩
  have hw : G (transversePart G J x z) (transversePart G J x z) = G z (transversePart G J x z) := by
    generalize ht : transversePart G J x z = t at hu hv ⊢
    nth_rw 1 [← ht]
    simp only [transversePart,map_sub,sub_apply,map_smul,smul_apply,hu,hv,smul_zero,sub_zero]
  rw [hw]
  simp only [transversePart,map_sub,map_smul,smul_eq_mul,m.symm z x,m.symm z (J x)]
  nlinarith only [sq_nonneg (G x z),sq_nonneg (G (J x) z)]

end AncientKRF.Holonomy
end
