import KRFRank.SecondEnd

/-! # The offset at a regular critical level away from both pairs of endpoint components -/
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

variable {H : FastSlice h p q r} {y : M}
open Newton
variable {c d k l s : ℝ}
variable {P Q z : M} {L B : ℝ}

def Away (_E : SixEnds H P Q x σ t L B) (y : M) : Prop :=
  ∀ s, s = L ∨ s = B → t < s →
    y ∉ fixedComponent (action h.kahler f (2*Real.pi/s)) P

theorem SixEnds.core_lower (E : SixEnds H P Q x σ t L B)
    (hy : gradFun G f y = 0) (hp : σ*f P < σ*f y) (hq : σ*f y < σ*f Q)
    (ha : Away E y) :
    0 < Module.finrank ℝ (weightSpace G y (-(σ*t))) ∧
    ∀ v c, v ≠ 0 → Weight G y v c → -t ≤ σ*c := by
  obtain ⟨s,hs,hr,hh,hm⟩ := E.lower_extreme hy hp hq
  have he : s = t := by
    rcases hs with e|e
    · exact e
    have hl : t ≤ s := e.elim (fun h => E.low.trans_eq h.symm) (fun h => E.large.le.trans_eq h.symm)
    exact le_antisymm (le_of_not_gt fun h => ha s e h hm) hl
  subst s
  exact ⟨hr,hh⟩

variable [SigmaCompactSpace M]

theorem SixEnds.core_square (E : SixEnds H P Q x σ t L B)
    (hy : gradFun G f y = 0) (hp : σ*f P < σ*f y) (hq : σ*f y < σ*f Q)
    (hf : f y ≠ 3) (ha : Away E y) (hb : Away E.reverse y) : (3-f y)^2 = 4*t^2 := by
  obtain ⟨h₁,h₂⟩ := E.core_lower hy hp hq ha
  obtain ⟨h₃,h₄⟩ := E.reverse.core_lower hy (by simpa using hq) (by simpa using hp) hb
  have hs (v c) (hv : v ≠ 0) (hc : Weight G y v c) : c = t ∨ c = -t ∨ c = 0 := by
    have hle : |c| ≤ t := by
      rw [← one_mul |c|,← E.abs_sign,← abs_mul,abs_le]
      exact ⟨h₂ v c hv hc,by linarith only [h₄ v c hv hc]⟩
    have ht := E.saddle.pos
    rcases small_turn ht (hle.trans_lt (by linarith only [ht])) (E.period.2 y hy v c hv hc) with h|h
    · exact .inr (.inr h)
    rcases abs_choice c with e|e
    · exact .inl (e.symm.trans h)
    exact .inr (.inl (by linarith only [h,e]))
  have hn : 0 < Module.finrank ℝ (weightSpace G y t) ∧
      0 < Module.finrank ℝ (weightSpace G y (-t)) := by
    rcases E.sign with h|h
    · rw [h,one_mul] at h₁
      rw [h,neg_one_mul,neg_neg] at h₃
      exact ⟨h₃,h₁⟩
    rw [h,neg_one_mul,neg_neg] at h₁
    rw [h,neg_neg,one_mul] at h₃
    exact ⟨h₁,h₃⟩
  obtain ⟨i,hi⟩ := even_weightSpace h.kahler y t
  obtain ⟨j,hj⟩ := even_weightSpace h.kahler y (-t)
  rcases h.balanced_six E.dim hy E.saddle.pos (H.regular_levels_six E.dim hy hf)
    (by omega) (by omega) hs with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> ring


end Soliton
end AncientKRF
end
