import FullKRF.SimonsExtension

/-! # The extended complex structure commutes with every infinitesimal rotation of the system -/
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

variable {P J : Module.End ℝ V}

namespace Extension
theorem corner (h : Extension H x y J) (hu : Pair P x y) (v : V) : J (P v) = P (J v) := by
  have h₁ : ⟪x,J v⟫ = -⟪y,v⟫ := by rw [← h.left,h.skew,neg_neg]
  have h₂ : ⟪y,J v⟫ = ⟪x,v⟫ := by rw [← h.left,h.skew,h.square,inner_neg_right,neg_neg]
  rw [hu.expand,hu.expand,map_add,map_smul,map_smul,h.left,h.right,h₁,h₂,neg_smul,smul_neg,add_comm]

theorem entry (h : Extension H x y J) (hu : Pair P x y) (hs : System H)
    (ha : A ∈ H) (v : V) : J (P (A v)) = P (A (J v)) := by
  have h₁ : ⟪x,A (J v)⟫ = -⟪y,A v⟫ := by
    rw [← neg_eq_iff_eq_neg.mpr (hs.skew ha x (J v)),← neg_eq_iff_eq_neg.mpr (h.skew (A x) v),
      h.action ha,hs.skew ha y v,neg_neg]
  have h₂ : ⟪y,A (J v)⟫ = ⟪x,A v⟫ := by
    rw [← neg_eq_iff_eq_neg.mpr (hs.skew ha y (J v)),← neg_eq_iff_eq_neg.mpr (h.skew (A y) v),
      h.other ha,inner_neg_left,hs.skew ha x v,neg_neg,neg_neg]
  rw [hu.expand,hu.expand,map_add,map_smul,map_smul,h.left,h.right,h₁,h₂,neg_smul,smul_neg,add_comm]

theorem across (h : Extension H x y J) (hu : Pair P x y) (hs : System H)
    (ha : Across H P A) (v : V) : J (A v) = A (J v) := by
  conv_lhs => rw [← ha.flip v,map_add]
  rw [h.entry hu hs ha.mem,h.commute_plane hu ha.mem,h.corner hu,ha.flip]

theorem commutes (h : Extension H x y J) (hu : Pair P x y) (hs : Transitive H)
    (hp : MinimalProjection H P) (ha : A ∈ H) (v : V) : J (A v) = A (J v) := by
  obtain ⟨B,hB,hb⟩ := hs.across hp hu.left (show P (v-P v) = 0 by
    rw [map_sub,hp.proj,sub_self]) (unit_ne_zero hu.first)
  have he := h.action (hs.closed ha hB.mem)
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,map_sub,
    h.across hu hs.toSystem hB (A x),h.action ha] at he
  have hm : J (A (B x)) = A (J (B x)) := by
    rw [h.action hB.mem]
    linear_combination (norm := abel) he
  have hv : v = P v + B x := by rw [hb]; abel
  conv_lhs => rw [hv,map_add,map_add,h.commute_plane hu ha,hm]
  rw [← map_add,← map_add,← hv]

end Extension

end AncientKRF.Paper.Simons
end
