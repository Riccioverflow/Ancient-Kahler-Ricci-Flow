import KRFRank.MiddleLinks
import KRFRank.SlowRank

/-! # The middle weights are opposites and the complementary speed is no smaller -/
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

variable {H : FastSlice h p q r} {S : ThreeSaddle H x a b d z e}



theorem TopSlow.lower_unit (D : TopSlow S t) :
    ∃ w, G.inner p w w = 1 ∧ Weight G p w t := by
  apply unit_of_weight_rank
  rw [D.lower_rank]
  omega

theorem TopSlow.balance (D : TopSlow S t) : a = -b := D.equal_speeds D.lower_unit

theorem TopSlow.bottom_period (D : TopSlow S t) {w : Tw p} {c : ℝ}
    (hw : G.inner p w w = 1) (hw' : Weight G p w c) :
    Real.cos (c*(2*Real.pi/a)) = 1 := by
  have hmem := fixed_flip (action_fixed h.kahler S.critical _) D.saddle_links.2
  rw [abs_of_neg S.neg,← D.balance] at hmem
  obtain ⟨l,v,hv,hv',hc⟩ :=
    hw'.match_component hw h.positive h.soliton H.lower S.critical hmem
  have hs : Real.cos (l*(2*Real.pi/a)) = 1 := by
    refine (angle_at_period S.pos ?_).1
    rcases S.spectrum _ _ (unit_nonzero hv) hv' with he|he|he
    · exact .inr (by rw [he,abs_of_pos S.pos])
    · exact .inr (by rw [he,abs_of_neg S.neg,D.balance])
    exact .inl he
  rw [show l-c = -(c-l) by ring,neg_mul,Real.cos_neg,cos_turn_diff hs] at hc
  exact hc

theorem TopSlow.complement (D : TopSlow S t) :
    ∃ w, G.inner p w w = 1 ∧ Weight G p w (r-t) := by
  obtain ⟨w,hw,hw'⟩ := D.unit
  obtain ⟨l,v,hv,hv',hc⟩ := hw'.match_component hw h.positive h.soliton H.upper H.lower
    (fixed_flip (action_fixed h.kahler H.lower _) H.same)
  have h₁ := (hv'.endpoint_signs hv h.soliton h.kahler H.lower).1 (fun z => (H.range z).1)
  have h₂ := (abs_le.mp (H.bound _ _ _ (unit_nonzero hv) hv')).2
  have h₃ : 0 < l - -t := by linarith only [D.pos,h₁]
  have h₄ : |l - -t| < 2*r := by rw [abs_of_pos h₃]; linarith only [D.below,h₂]
  rcases small_turn H.pos h₄ hc with h₀|h₀
  · exact (h₃.ne' h₀).elim
  rw [abs_of_pos h₃] at h₀
  exact ⟨v,hv,by rwa [show r-t = l by linarith only [h₀]]⟩

theorem TopSlow.bounds (D : TopSlow S t) : a ≤ r-t ∧ r < 2*t := by
  obtain ⟨w,hw,hw'⟩ := D.complement
  have h₁ := speed_bound S.pos (sub_pos.mpr D.below).ne' (D.bottom_period hw hw')
  rw [abs_of_pos (sub_pos.mpr D.below)] at h₁
  obtain ⟨v,hv,hv'⟩ := D.lower_unit
  obtain ⟨u,hu,hu'⟩ := H.complement hv hv' D.pos D.below
  have ht := D.greatest u (r-t) (unit_nonzero hu)
    (by rw [neg_sub]; exact hu') (by linarith only [D.pos])
  refine ⟨h₁,lt_of_le_of_ne (by linarith only [ht]) fun he => D.not_fast ?_⟩
  rw [he,neg_mul,Real.cos_neg,mul_assoc,mul_div_cancel₀ _ D.pos.ne']
  simpa using Real.cos_nat_mul_two_pi 2



end Soliton
end AncientKRF
end
