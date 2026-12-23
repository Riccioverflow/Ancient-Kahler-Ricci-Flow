import FullKRF.PeriodTransport

/-! # The path argument (3.2) under the factor estimates and local matching -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {m l : ℕ} {a α e x y u v A V R S t : ℝ}

/-- A preconnected family of centers suffices. The proof uses local
propagation in both directions instead of fixing a mesh for the path. -/
theorem period_path {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (r : T → ℝ) (P : T → FactorPeriods m) (h₀ : Margins m α a e)
    (hr : ∀ u, 0 < r u) (hp : ∀ u, (P u).Estimates (r u) a e)
    (hm : ∀ u, ∀ᶠ v in 𝓝 u, (P u).Match (P v) a ∧ (P v).Match (P u) a)
    (u v : T) (hu : ∀ z, r z ≤ r u) : (1-α)*r u < r v := by
  let Q (z : T) := (P u).Tracked (P z) a
  have hq (z : T) : ∀ᶠ w in 𝓝 z, (Q z → Q w) ∧ (Q w → Q z) := by
    filter_upwards [hm z] with w hw
    exact ⟨fun h => FactorPeriods.Tracked.step h hw.1 h₀ (hr w) (hu w) (hp u) (hp w),
       fun h => FactorPeriods.Tracked.step h hw.2 h₀ (hr z) (hu z) (hp u) (hp z)⟩
  have ht : Q u → Q v := PreconnectedSpace.induction₂' (fun z w => Q z → Q w)
    hq ⟨fun _ _ _ h₁ h₂ => h₂ ∘ h₁⟩ u v
  have hv : (P u).Tracked (P v) a := ht ((P u).tracked_self h₀.floor_pos)
  exact hv.bound h₀ (hr u) (hr v) (hp u) (hp v)

theorem margins_exist (hm : 0 < m) (hp : 0 < α) (hh : α ≤ 1/2) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ e : ℝ, 0 ≤ e → e < α/8 → Margins m α a e := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm₀ : 0 < (m:ℝ) := zero_lt_one.trans_le hm'
  refine ⟨α/(16*m),by positivity,(div_lt_iff₀ (by positivity)).mpr (by linarith),?_⟩
  intro e he he'
  refine ⟨hp,hh,by positivity,le_of_eq ?_,he,he'⟩
  field_simp
  norm_num

end Paper
end AncientKRF
end
