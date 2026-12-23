import KRFRank.PositivePoint

/-! # The smaller gap between the two slow speeds is a global period parameter -/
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
variable {D : SixSpectrum H P Q σ a b c d}
variable [SigmaCompactSpace M] {S : Finset M}
variable {U : UpperPair D x}
variable {V : OtherTriple U y}

namespace SixSpectrum

omit [SigmaCompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem target (D : SixSpectrum H P Q σ a b c d)
    (hr : 0 < Module.finrank ℝ (weightSpace G Q (σ*t))) :
    t = -d ∨ t = -c ∨ t = -r := by
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank hr
  have hn := D.axis.nonzero
  rcases D.last.mem (unit_nonzero hv) hw with he|he|he <;> rw [neg_mul,← mul_neg] at he
  · exact .inl (mul_left_cancel₀ hn he)
  · exact .inr (.inl (mul_left_cancel₀ hn he))
  exact .inr (.inr (mul_left_cancel₀ hn he))

omit [SigmaCompactSpace M] [NeZero n] [ConnectedSpace M] in
theorem contains (D : SixSpectrum H P Q σ a b c d)
    (T : Triple G Q (σ*l) (σ*s) (σ*t)) (hr : 0 < Module.finrank ℝ (weightSpace G Q (-σ*k))) :
    l = -k ∨ s = -k ∨ t = -k := by
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank hr
  rw [neg_mul,← mul_neg] at hw
  rcases T.mem (unit_nonzero hv) hw with he|he|he
  · exact .inl (mul_left_cancel₀ D.axis.nonzero he.symm)
  · exact .inr (.inl (mul_left_cancel₀ D.axis.nonzero he.symm))
  exact .inr (.inr (mul_left_cancel₀ D.axis.nonzero he.symm))

end SixSpectrum

omit [SigmaCompactSpace M] in
theorem OtherTriple.period (V : OtherTriple U y) : CriticalPeriod G f (b-a) := by
  have hl := U.speeds.1
  have ho := U.order
  have ha := D.left
  have he := D.outer
  have hf := D.inner
  have hc := D.reverse.mid
  obtain ⟨_,u,v,w,T,_,hv,hw⟩ := D.axis.arrive hl V.critical V.weights.swap
    (by linarith only [hl,ha]) (by linarith only [hl,ho])
  have ev : v = -r := by
    rcases D.target T.swap.first with e|e|e
    · linarith only [hv.gap,ho,hl,e]
    · linarith only [hv.gap,hc,ho,hl,e]
    exact e
  have ew : w = -c ∨ w = -d := by
    have h₁ := D.contains T D.last.first
    have h₂ := D.contains T D.last.swap.first
    rcases h₁ with e|e|e
    · rcases h₂ with g|g|g
      · linarith only [hc,e,g]
      · linarith only [ev,he,ha,hc,g]
      exact .inl g
    · linarith only [ev,he,ha,e]
    exact .inr e
  let θ := 2*Real.pi/(b-a)
  have hd : Real.cos (d*θ) = 1 := by
    have h₁ := hv.turn
    rw [show -a-v = d by linarith only [he,ev]] at h₁
    exact h₁
  have h₀ : Real.cos ((b-a)*θ) = 1 := (angle_at_period hl (.inr (abs_of_pos hl))).1
  have hc' : Real.cos (c*θ) = 1 := by
    rw [show c = d-(b-a) by linarith only [he,hf],cos_turn_diff h₀,hd]
  have hw' : Real.cos (w*θ) = 1 := by
    rcases ew with e|e <;> rw [e,neg_mul,Real.cos_neg]
    · exact hc'
    exact hd
  have ha' : Real.cos (a*θ) = 1 := by
    have h₁ : Real.cos ((d-a)*θ) = 1 := (Newton.paired_phase hw.turn).mp hw'
    rwa [← neg_sub a d,neg_mul,Real.cos_neg,cos_turn_diff hd] at h₁
  apply h.full_period V.critical hl
  intro z s hz hs
  change Real.cos (s*θ) = 1
  rcases V.weights.mem hz hs with e|e|e <;> rw [e,D.axis.angle]
  · rwa [neg_mul,Real.cos_neg]
  · exact h₀
  exact (Newton.paired_phase hw.turn).mp hw'


end Soliton
end AncientKRF
end
