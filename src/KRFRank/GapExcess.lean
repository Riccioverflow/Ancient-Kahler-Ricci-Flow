import KRFRank.GapProduct

/-! # Exact integer comparisons for complex dimensions four through 131 -/
namespace AncientKRF.Soliton

def gapExcess (m : ℕ) : Prop :=
  m.factorial*(m+1)*27182818286^(m+1) <
    (m+4)*(gapProduct m 2 (m-2)+(m+1)^m)*10000000000^(m+1)

instance (m : ℕ) : Decidable (gapExcess m) := by unfold gapExcess; infer_instance

set_option maxRecDepth 3200 in
set_option maxHeartbeats 3600000 in
theorem gapExcess_range : ∀ i : Fin 128, gapExcess (i.val+4) := by
  decide +kernel

theorem gapExcess_of_le {m : ℕ} (hl : 4 ≤ m) (hu : m ≤ 131) : gapExcess m := by
  have h := gapExcess_range ⟨m-4,by omega⟩
  simpa only [Nat.sub_add_cancel hl] using h

end AncientKRF.Soliton
