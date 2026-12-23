import KRFRank.FourthCorrection

/-! # The quartic identity for the four complementary critical offsets -/
noncomputable section
namespace AncientKRF.Soliton
set_option maxHeartbeats 3000000
variable {t L B r : ℝ}

def endOffset (t L B r : ℝ) := fourthCorrection t (2*(r+L+B)) (r*L*B)

def middleOffset (t L B r : ℝ) :=
  fourthCorrection t (2*(B+(B-L)-(r-B))) (B*(B-L)*(r-B))

theorem four_offsets (t : ℝ) (hl : 0 < L) (hb : L < B) (hr : B < r) :
    endOffset t L B r - endOffset t (r-B) (r-L) r +
      (middleOffset t L B r - middleOffset t (r-B) (r-L) r) = 0 := by
  have hB := hl.trans hb
  have he := hB.trans hr
  have h₁ := sub_pos.mpr hb
  have h₂ := sub_pos.mpr hr
  have h₃ := sub_pos.mpr (hb.trans hr)
  unfold endOffset middleOffset fourthCorrection
  rw [show r-L-(r-B) = B-L by ring,show r-(r-L) = L by ring]
  field_simp
  ring

end AncientKRF.Soliton
end
