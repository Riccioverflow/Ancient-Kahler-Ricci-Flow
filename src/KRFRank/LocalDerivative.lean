import KRFRank.TerminalSpace
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Bounds from critical projections for smooth maps in coordinates -/
noncomputable section
open Set Filter Function
open scoped Topology

namespace AncientKRF.Soliton.Band
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [TopologicalSpace X]

variable {r δ : ℝ} {i j n : ℕ} {u : ℕ → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C B K a ε : ℝ} {L : E →L[ℝ] E} {w : ℕ → E}


open scoped ContDiff
variable {R : E → E} {P : E →L[ℝ] E} {D : E → ℝ} {k : ℕ}

theorem local_derivative (hR : ContDiffAt ℝ ∞ R 0) (hr : 0 < r) (hr' : r < 1)
    (hc : 0 < C) (hb : 0 < B)
    (ht : ∀ᶠ z in 𝓝 (0:E), R (P z) = P z ∧ Terminal (fderiv ℝ R (P z)) C k)
    (he : ∀ᶠ z in 𝓝 (0:E), dist z (P z)^2 ≤ B * D z) :
    ∃ δ > (0:ℝ), ∃ Z ∈ 𝓝 (0:E),
      ∀ (z : ℕ → E) (u : ℕ → ℝ) (n : ℕ), (∀ i < n, z i ∈ Z) →
      (∀ i < n, z (i+1) = R (z i)) → (∀ i < n, D (z i) = u (i+1) - u i) →
      (∀ i < n, -u (i+1) ≤ r^2 * (-u i) ∧ u i ≤ r^2 * u (i+1)) →
      -u 0 ≤ δ^2 → u n ≤ δ^2 → BoundedEnd (fderiv ℝ R) z n k C := by
  obtain ⟨l,U,hU,hl⟩ := (hR.of_le (m := 1) (by simp)).exists_lipschitzOnWith
  obtain ⟨m,V,hV,hm⟩ := (hR.fderiv_right (m := 1) (by simp)).exists_lipschitzOnWith
  let b : ℝ := 1 + l + B
  let K : ℝ := m + 1
  have hb' : 1 ≤ b := by unfold b; linarith only [l.coe_nonneg,hb]
  have hB : B ≤ b^2 := by
    have hb'' : B ≤ b := by unfold b; linarith only [l.coe_nonneg]
    nlinarith only [hb',hb'']
  have hk : 0 < K := by unfold K; positivity
  have hk' : (m:ℝ) ≤ K := le_add_of_nonneg_right zero_le_one
  obtain ⟨a,ha,ha'⟩ := choose_scale hr' hc (one_pos.trans_le hb') hk
  let T := {q | q ∈ V ∧ Terminal (fderiv ℝ R q) C k}
  have hp : Tendsto P (𝓝 0) (𝓝 0) := by simpa using (P.continuous.continuousAt (x := 0)).tendsto
  have hh : ∀ᶠ v in 𝓝 (0:E), v ∈ V ∧ P v ∈ T ∧ dist v (P v)^2 ≤ b^2 * D v ∧
      dist v (R v) ≤ b * dist v (P v) := by
    filter_upwards [hU,hV,hp hU,hp hV,ht,he] with v hv hv' hw hw' ht' he'
    refine ⟨hv',⟨hw',ht'.2⟩,he'.trans (mul_le_mul_of_nonneg_right hB ?_),?_⟩
    · exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans he') hb
    have h := hl.dist_le_mul v hv (P v) hw
    rw [ht'.1,dist_comm (R v)] at h
    refine (dist_triangle v (P v) (R v)).trans ((add_le_add le_rfl h).trans ?_)
    unfold b
    linarith only [mul_nonneg hb.le (dist_nonneg (x := v) (y := P v))]
  obtain ⟨Z,hZ,ho,hz⟩ := mem_nhds_iff.mp hh
  refine ⟨a*(1-r),mul_pos ha (sub_pos.mpr hr'),Z,ho.mem_nhds hz,
    fun z u n hi hs hd h hl' hu => ?_⟩
  refine terminal_space hr hr' ha hb' hc hk ha' (T := T) ⟨P 0,(hZ hz).2.1⟩
    (fun _ hq => hq.2) h hl' hu (fun i hi' => ?_) (fun i hi' q hq => ?_)
  · rw [hs i hi',← hd i hi']
    exact ⟨P (z i),(hZ (hi i hi')).2⟩
  rw [← dist_eq_norm]
  exact (hm.dist_le_mul _ (hZ (hi i hi')).1 q hq.1).trans
    (mul_le_mul_of_nonneg_right hk' dist_nonneg)


end AncientKRF.Soliton.Band
end
