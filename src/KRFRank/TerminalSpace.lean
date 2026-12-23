import KRFRank.HeightReference
import Mathlib.LinearAlgebra.Dimension.Finrank
import KRFRank.DerivativeControl

/-! # An entire terminal subspace with a common bound independent of the segment length -/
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


variable {A : E → E →L[ℝ] E} {k : ℕ} {T : Set E} {z : ℕ → E}

def Terminal (L : E →L[ℝ] E) (C : ℝ) (k : ℕ) :=
  ∃ U : Submodule ℝ E, Module.finrank ℝ U = k ∧ ∀ v ∈ U, Tests L C v

def BoundedEnd (A : E → E →L[ℝ] E) (z : ℕ → E) (n k : ℕ) (C : ℝ) :=
  ∃ U : Submodule ℝ E, Module.finrank ℝ U = k ∧
    ∀ w : ℕ → E, (∀ j < n, w (j+1) = A (z j) (w j)) → w n ∈ U →
      ‖w n‖ ≤ 2*C^2 * ‖w 0‖

theorem terminal_space (hr : 0 < r) (hr' : r < 1) (ha : 0 < a) (hb : 1 ≤ B)
    (hc : 0 < C) (hk : 0 < K) (ht : 4*C^2 * (K*(3*B^2*a)/(1-r)) ≤ 1)
    (hT : T.Nonempty) (hf : ∀ q ∈ T, Terminal (A q) C k)
    (h : ∀ j < n, -u (j+1) ≤ r^2 * (-u j) ∧ u j ≤ r^2 * u (j+1))
    (hl : -u 0 ≤ (a*(1-r))^2) (hu : u n ≤ (a*(1-r))^2)
    (hd : ∀ i < n, ∃ q ∈ T, dist (z i) q ^ 2 ≤ B^2 * (u (i+1)-u i) ∧
      dist (z i) (z (i+1)) ≤ B * dist (z i) q)
    (hA : ∀ i < n, ∀ q ∈ T, ‖A (z i) - A q‖ ≤ K * dist (z i) q) :
    BoundedEnd A z n k C := by
  have hh : ∃ q ∈ T, ∀ i < n, dist (z i) q ≤ (3 * B^2 * a) * weight r n i := by
    by_cases hn : 0 < n
    · exact projected_distance hr hr' ha hb hn h hl hu hd
    exact hT.imp (fun _ hq => ⟨hq,fun i hi => False.elim (hn (Nat.zero_le i |>.trans_lt hi))⟩)
  obtain ⟨q,hq,hd'⟩ := hh
  obtain ⟨U,hU,h'⟩ := hf q hq
  exact ⟨U,hU,fun w hw hv => derivative_control hr hr' hc ha hk ht hd'
    (fun j hj => hA j hj q hq) hw (h' _ hv)⟩


end AncientKRF.Soliton.Band
end
