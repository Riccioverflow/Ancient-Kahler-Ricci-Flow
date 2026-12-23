import KRFRank.TerminalTrace

/-! # A larger gap in both directions at a strict saddle -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
variable {J : TangentJ (𝓡 n) M}

open TwoPlanes DifferentialGeometry.Geometry.Operator
open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n

local notation "Rk" => Module.finrank ℝ Eu

local notation "TM" => TangentBundle I₁ M
local notation "Tw" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; Eu, Tw⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open TensorNabla TensorNabla.Regularity

variable {A : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M} {θ σ a b t r : ℝ} {x p q : M}
    {u v : TangentSpace (𝓡 n) x} {hk : IsKahler G J} {h : StrictShrinker G J f}

variable [CompactSpace M]

open EntropyRigidity
variable [NeZero n]

variable [ConnectedSpace M] {d z e m : ℕ}


variable {H : FastSlice h p q r}

theorem ThreeSaddle.left_separation (S : ThreeSaddle H x a b d 0 e) (he : 0 < e) :
    (n+2:ℝ)+2*(e+1:ℝ) ≤ (f x-f p)/(-b) := by
  obtain ⟨v,hv,hv'⟩ := S.down
  have hh : b*a < 0 := mul_neg_of_neg_of_pos S.neg S.pos
  have hdim : n = 2*(d+e+2) := by simpa using S.dim
  have hi : n < Module.finrank ℝ (weightSpace G x a) + Module.finrank ℝ (weightSpace G p r) +
      Module.finrank ℝ (weightSpace G p 0) := by
    rw [S.plus,S.fast_rank,S.bottom]
    omega
  have hs (w c) (hw : w ≠ 0) (hc : Weight G x w c) : c = b ∨ b*c ≤ 0 := by
    rcases S.spectrum w c hw hc with h₁|h₁|h₁
    · exact .inr (by rw [h₁]; exact hh.le)
    · exact .inl h₁
    exact .inr (by rw [h₁,mul_zero])
  obtain ⟨hc,hl⟩ := H.terminal_gap S.critical hv hv' S.neg.ne
    (fun z => mul_le_mul_of_nonpos_left (H.range z).1 S.neg.le) hs hh H.pos.ne' hi
  have hr : 2*(-b) ≤ r-a := by
    have h₁ : |b| < r-a := by rw [abs_of_neg S.neg]; linarith only [S.strict_width]
    have h₂ := h₁.trans_eq (abs_of_pos ((abs_nonneg _).trans_lt h₁)).symm
    rw [← abs_of_neg S.neg,← abs_of_pos ((abs_nonneg _).trans_lt h₁)]
    by_contra! h₃
    exact (small_turn (abs_pos.mpr S.neg.ne) h₃ hc).elim
      (fun h₄ => by rw [h₄,abs_zero] at h₂; exact (abs_nonneg _).not_gt h₂) h₂.ne'
  have ht := h.terminal_trace (σ := 1) (a := -b) H.lower H.pos.ne' (fun w c hw hw' h₀ => by
    rw [one_mul]
    apply le_of_mul_le_mul_left _ (neg_pos.mpr S.neg)
    linarith only [hl w c hw hw' h₀])
  rw [S.fast_rank,S.bottom] at ht
  push_cast at ht
  have hn : (n:ℝ) = 2*((d:ℝ)+e+2) := by exact_mod_cast hdim
  apply (le_div_iff₀ (neg_pos.mpr S.neg)).mpr
  have hr' := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (e:ℝ)+1)
  linarith only [ht,S.trace,hr',congrArg (fun z : ℝ => z*b) hn]

theorem ThreeSaddle.right_separation (S : ThreeSaddle H x a b d 0 e) (hd : 0 < d) :
    (n+2:ℝ)+2*(d+1:ℝ) ≤ (f q-f x)/a := by
  obtain ⟨v,hv,hv'⟩ := S.up
  have hh : a*b < 0 := mul_neg_of_pos_of_neg S.pos S.neg
  have hdim : n = 2*(d+e+2) := by simpa using S.dim
  have hi : n < Module.finrank ℝ (weightSpace G x b) + Module.finrank ℝ (weightSpace G q (-r)) +
      Module.finrank ℝ (weightSpace G q 0) := by
    rw [S.minus,S.fast_rank_top,S.top]
    omega
  have hs (w c) (hw : w ≠ 0) (hc : Weight G x w c) : c = a ∨ a*c ≤ 0 := by
    rcases S.spectrum w c hw hc with h₁|h₁|h₁
    · exact .inl h₁
    · exact .inr (by rw [h₁]; exact hh.le)
    exact .inr (by rw [h₁,mul_zero])
  obtain ⟨hc,hl⟩ := H.terminal_gap S.critical hv hv' S.pos.ne'
    (fun z => mul_le_mul_of_nonneg_left (H.range z).2 S.pos.le) hs hh (neg_ne_zero.mpr H.pos.ne') hi
  have hr : 2*a ≤ r+b := by
    have h₁ : -r-b < 0 := by linarith only [S.strict_width,S.pos]
    have h₂ : |a| < |-r-b| := by rw [abs_of_pos S.pos,abs_of_neg h₁]; linarith only [S.strict_width]
    have h₃ : 2*|a| ≤ |-r-b| := by
      by_contra! h₄
      exact (small_turn (abs_pos.mpr S.pos.ne') h₄ hc).elim
        (fun h₅ => by rw [h₅,abs_zero] at h₂; exact (abs_nonneg _).not_gt h₂) h₂.ne'
    rw [abs_of_pos S.pos,abs_of_neg h₁] at h₃
    linarith only [h₃]
  have ht := h.terminal_trace (σ := -1) (a := a) H.upper (neg_ne_zero.mpr H.pos.ne')
    (fun w c hw hw' h₀ => by
      apply le_of_mul_le_mul_left _ S.pos
      linarith only [hl w c hw hw' h₀])
  rw [S.fast_rank_top,S.top] at ht
  push_cast at ht
  have hn : (n:ℝ) = 2*((d:ℝ)+e+2) := by exact_mod_cast hdim
  apply (le_div_iff₀ S.pos).mpr
  have hr' := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (d:ℝ)+1)
  linarith only [ht,S.trace,hr',congrArg (fun z : ℝ => z*a) hn]


end Soliton
end AncientKRF
end
