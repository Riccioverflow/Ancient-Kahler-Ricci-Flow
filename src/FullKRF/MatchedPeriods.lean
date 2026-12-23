import FullKRF.PeriodPath
import FullKRF.ScalarCrossing

/-! # Endpoint consequences of factor matching on a high-curvature region -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {m l : ℕ} {a α e x y u v A V R S t : ℝ}

variable {T : Type*} [TopologicalSpace T] {r : T → ℝ} {c : ℝ}

/-- Numerical and overlap data on the superlevel set. No restriction
is made on the curvature elsewhere. -/
def MatchedPeriods (r : T → ℝ) (c : ℝ) (m : ℕ) (a e : ℝ) : Prop :=
  ∃ P : {x // c ≤ r x} → FactorPeriods m,
    (∀ u, (P u).Estimates (r u.val) a e) ∧
    ∀ u, ∀ᶠ v in 𝓝 u, (P u).Match (P v) a ∧ (P v).Match (P u) a

theorem MatchedPeriods.preconnected (h : MatchedPeriods r c m a e)
    (h₀ : Margins m α a e) (hc : 0 < c)
    {U : Set T} (hu : IsPreconnected U) (hh : ∀ z ∈ U, c ≤ r z)
    {p q : T} (hp : p ∈ U) (hq : q ∈ U) (hb : ∀ z ∈ U, r z ≤ r p) :
    (1-α)*r p < r q := by
  obtain ⟨P,hP,hm⟩ := h
  let i : U → {x // c ≤ r x} := fun z => ⟨z.val,hh z.val z.property⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let : PreconnectedSpace U := Subtype.preconnectedSpace hu
  exact period_path (fun z : U => r z.val) (P ∘ i) h₀
    (fun z => hc.trans_le (i z).property) (fun z => hP _)
    (fun z => hi.continuousAt.eventually (hm (i z))) ⟨p,hp⟩ ⟨q,hq⟩
    (fun z => hb _ z.property)

variable [PathConnectedSpace T]

theorem MatchedPeriods.no_crossing (h : MatchedPeriods r c m a e)
    (h₀ : Margins m α a e) (hc : 0 < c) (hr : Continuous r)
    (hy : 0 < y) (hl : c ≤ (1-α)*y) {p : T} (hp : y ≤ r p) (q : T) :
    (1-α)*y < r q := by
  by_contra! hq
  have hle : (1-α)*y ≤ y := by nlinarith only [mul_pos h₀.positive hy]
  obtain ⟨U,hu,hf,⟨u,hU,hrU⟩,⟨v,hV,hrV⟩⟩ := crossing_set hr hle hp hq
  have h' := h.preconnected h₀ hc hu (fun _ hz => hl.trans (hf hz).1)
    hU hV (fun _ hz => (hf hz).2.trans hrU.ge)
  rw [hrU,hrV] at h'
  exact lt_irrefl _ h'

theorem MatchedPeriods.twenty (h : MatchedPeriods r 10 m a e)
    (h₀ : Margins m (1/2) a e) (hr : Continuous r) {p : T} (hp : r p = 1) (z : T) :
    r z < 20 := by
  by_contra! hz
  have h' := h.no_crossing h₀ (by norm_num) hr (y := 20) (by norm_num) (by norm_num) hz p
  linarith only [hp,h']

def relativeDrop (δ : ℝ) : ℝ := min (1/4) (δ/(2*(1+δ)))

theorem relativeDrop_bounds {δ : ℝ} (hδ : 0 < δ) :
    0 < relativeDrop δ ∧ relativeDrop δ ≤ 1/4 ∧
      relativeDrop δ ≤ δ ∧ 1 ≤ (1-relativeDrop δ)*(1+δ) := by
  have hm : relativeDrop δ ≤ δ/(2*(1+δ)) := min_le_right _ _
  have hb := (le_div_iff₀ (by positivity : 0 < 2*(1+δ))).mp hm
  have hp : 0 < relativeDrop δ := by unfold relativeDrop; positivity
  exact ⟨hp,min_le_left _ _,by nlinarith,by linarith⟩

theorem MatchedPeriods.relative (h : MatchedPeriods r 1 m a e)
    {δ : ℝ} (hδ : 0 < δ) (h₀ : Margins m (relativeDrop δ) a e) (hr : Continuous r)
    {p : T} (hp : 2 ≤ r p) (z : T) : |r z / r p - 1| ≤ δ := by
  obtain ⟨_,hb,hd,hi⟩ := relativeDrop_bounds hδ
  have hp' : 0 < r p := by linarith
  have ht (q : T) (hq : 2 ≤ r q) := h.no_crossing h₀ zero_lt_one hr (y := r q)
    (by linarith) (by nlinarith) (p := q) le_rfl
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp',div_le_iff₀ hp']
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith : -δ+1 ≤ 1-relativeDrop δ) hp'.le)
      (ht p hp z).le
  · rcases le_total (r z) (r p) with hle | hle
    · nlinarith
    have hz := hp.trans hle
    have ha := mul_le_mul_of_nonneg_right hi (by linarith : 0 ≤ r z)
    have h' := mul_lt_mul_of_pos_right (ht z hz p) (by positivity : 0 < 1+δ)
    linarith only [ha,h']

end Paper
end AncientKRF
end
