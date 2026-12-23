import KRFRank.SecondTransfer
import KRFRank.BalancedSpeeds

/-! # The two periods determine the ratio of the largest speeds -/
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



theorem TopSlow.disjoint (D : TopSlow S t) {s : ℝ} (hs : a < s) :
    x ∉ fixedComponent (action h.kahler f (2*Real.pi/s)) p := by
  intro hx
  have hw : ReturnSign G x (2*Real.pi/s) 1 := by
    intro w c hw hw' hc
    rw [one_mul]
    rcases S.spectrum _ _ hw hw' with he|he|he
    · rw [he]; exact S.pos.le
    · rw [he] at hc
      have hl := speed_bound (S.pos.trans hs) S.neg.ne hc
      rw [abs_of_neg S.neg,← D.balance] at hl
      exact (hs.not_ge hl).elim
    rw [he]
  have he := hw.bound h one_ne_zero S.critical (fixed_flip (action_fixed h.kahler H.lower _) hx)
  linarith only [he,S.lower]

theorem TopSlow.bottom_bound (D : TopSlow S t) {s : ℝ} (hs : a < s) :
    Module.finrank ℝ (weightSpace G p s) ≤ 2*(e+1) := by
  have hp := S.pos.trans hs
  have hl := h.fixed_bound H.lower S.critical hp.ne'
    (angle_at_period hp (.inr (abs_of_pos hp))).1 (D.disjoint hs)
  rw [S.bottom,S.middle] at hl
  have hn := S.dim
  obtain ⟨k,hk⟩ := even_weightSpace h.kahler p s
  omega

theorem TopSlow.ratio (D : TopSlow S t) : 2*(r-t) = t := by
  by_contra hn
  obtain ⟨u,c,hu,hc⟩ := weight_basis h.kahler h.positive p
  obtain ⟨v,l,hv,hl⟩ := weight_basis h.kahler h.positive q
  obtain ⟨ρ,hρ⟩ := weight_matching h.soliton H.lower H.upper
    (fixed_flip (action_fixed h.kahler H.upper _) D.same) hu hc hv hl
  obtain ⟨τ,hτ⟩ := weight_matching h.soliton H.upper H.lower
    (fixed_flip (action_fixed h.kahler H.lower _) H.same) hv hl hu hc
  have h₁ (i) : 0 ≤ c i ∧ c i ≤ r := by
    have ho : G.inner p (u i) (u i) = 1 := by simp [hu]
    exact ⟨((hc i).endpoint_signs ho h.soliton h.kahler H.lower).1 (fun y => (H.range y).1),
      (abs_le.mp (H.bound _ _ _ (u.ne_zero i) (hc i))).2⟩
  have h₂ (i) : l i = -r ∨ -t ≤ l i ∧ l i ≤ 0 := by
    have ho : G.inner q (v i) (v i) = 1 := by simp [hv]
    have hh := (abs_le.mp (H.bound _ _ _ (v.ne_zero i) (hl i))).1
    rcases hh.eq_or_lt with he|he
    · exact .inl he.symm
    have ht := D.greatest _ (-(l i)) (v.ne_zero i) (by rw [neg_neg]; exact hl i)
      (by linarith only [he])
    exact .inr ⟨by linarith only [ht],
      ((hl i).endpoint_signs ho h.soliton h.kahler H.upper).2 (fun y => (H.range y).2)⟩
  have hh := transfer_count D.pos D.below D.bounds.2 hn h₁ h₂ ρ τ hρ hτ
  rw [weight_count hu hc,weight_count hu hc,weight_count hu hc,S.fast_rank] at hh
  obtain ⟨w,hw,hw'⟩ := D.complement
  have hp := weight_rank_pos hw hw'
  have hb := D.bottom_bound (s := 2*(r-t)) (by linarith only [D.bounds.1,S.pos])
  omega



end Soliton
end AncientKRF
end
