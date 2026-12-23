import FullKRF.FrequencyComparison

/-! # The cutoff error can be added to the mass without changing its derivative -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Frequency
set_option maxHeartbeats 650000

variable {a b C : ℝ} {H D : ℝ → ℝ}


theorem regularize {u v m d a₀ a₁ B r e K : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hK : 0 ≤ K) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (he : e ≤ B*v + r)
    (hm : a₀ - K*u ≤ m) (hd : d ≤ a₁ + K*(u+v))
    (hl : -2 * (u+v+e) ≤ a₀)
    (hs : ∀ p : ℝ, a₁ - p*a₀ + 2*p*(v-p*u) ≤ 2*e) :
    let C := 2 + 2*B + K
    (-(C * (u+r+v)) ≤ m) ∧
      ∀ p : ℝ, 0 ≤ p → d - p*m + 2*p*(v - p*(u+r)) ≤ C*(v+(1+p)*(u+r)) := by
  dsimp only
  constructor
  · linarith only [hm,hl,he,mul_nonneg hB (add_nonneg hu hr),
      mul_nonneg hK (add_nonneg hr hv)]
  intro p hp
  have ht := mul_nonneg (mul_nonneg (show 0 ≤ 2 + 2*B by positivity) hp) hu
  linarith only [hs p,he,hd,mul_le_mul_of_nonneg_left hm hp,ht,
    mul_nonneg (sq_nonneg p) hr,mul_nonneg hK hr,mul_nonneg hB (add_nonneg hu hr),
    mul_nonneg hp (mul_nonneg (show 0 ≤ 2 + 2*B + K by positivity) hr),hu,hv]

end Frequency

end Paper
end AncientKRF
end
