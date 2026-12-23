import KRFRank.ProlongTransverse

/-! # A quantitative approximation of a complex rank one map by elements of the algebra -/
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

def lineMap (G : Form) (J : EndV) (x y : V) : EndV :=
  (G x).smulRight y + (G (J x)).smulRight (J y)

omit [FiniteDimensional ℝ V] in
theorem lineMap_apply (G : Form) (J : EndV) (x y z : V) :
    lineMap G J x y z = G x z • y + G (J x) z • J y := rfl

omit [FiniteDimensional ℝ V] in
theorem Prolong.residual (h : Prolong L d P) (hj : ComplexLinear L J) (G : Form) (x z : V) :
    ((d:ℝ)+1)⁻¹ • df P x z - lineMap G J x (P x) z =
      ((d:ℝ)+1)⁻¹ • df P x (transversePart G J x z) := by
  have ha : (d:ℝ)+1 ≠ 0 := by positivity
  rw [transversePart,map_sub,map_sub,map_smul,map_smul,hj _ (h.mem x),h.euler,map_smul,
    smul_sub,smul_sub,smul_comm ((d:ℝ)+1)⁻¹ (G x z),inv_smul_smul₀ ha,
    smul_comm ((d:ℝ)+1)⁻¹ (G (J x) z),inv_smul_smul₀ ha,lineMap_apply,sub_add_eq_sub_sub]

theorem Peak.approximation (a : Peak G d P x) (h : Prolong L d P)
    (hj : ComplexLinear L J) (m : Hermitian G J) (z : V) :
    let w := ((d:ℝ)+1)⁻¹ • df P x z - lineMap G J x (P x) z
    G w w ≤ G z z / ((d:ℝ)+1) := by
  obtain ⟨hu,hv,he⟩ := m.transverse a.unit z
  have hi : 0 < (d:ℝ)+1 := by positivity
  have hb := (a.transverse h hj m hu hv).trans (mul_le_mul_of_nonneg_left he hi.le)
  simp only [h.residual hj G x z,map_smul,smul_apply,smul_eq_mul]
  rw [← mul_assoc,← sq,inv_pow,← div_eq_inv_mul,div_le_div_iff₀ (by positivity) hi,sq]
  calc
    _ ≤ ((d:ℝ)+1) * G z z * ((d:ℝ)+1) := mul_le_mul_of_nonneg_right hb hi.le
    _ = _ := by ring

theorem Active.approximation (ha : Active L d) (m : Hermitian G J) (hj : ComplexLinear L J) :
    ∃ p : V × V, p ∈ {x | G x x = 1} ×ˢ {x | G x x = 1} ∧ ∃ A ∈ L,
      ∀ z, G (A z - lineMap G J p.1 p.2 z) (A z - lineMap G J p.1 p.2 z) ≤
        G z z / ((d:ℝ)+1) := by
  obtain ⟨P,x,h,a⟩ := ha.peak m
  exact ⟨(x,P x),⟨a.unit,a.value⟩,_,L.smul_mem ((d:ℝ)+1)⁻¹ (h.mem x),a.approximation h hj m⟩

end AncientKRF.Holonomy
end
