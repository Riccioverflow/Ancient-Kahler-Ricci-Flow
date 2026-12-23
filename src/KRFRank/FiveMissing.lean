import KRFRank.FiveSpeed

/-! # The direction of speed three cannot lead to the other three known points -/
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
variable [SigmaCompactSpace M] {S : Finset M}
variable {E : SixEnds H P Q x σ t L B} {U V : ℝ} {w : M}

omit [ConnectedSpace M] [NeZero n] [SigmaCompactSpace M] in
theorem SecondSaddle.five_missing (Y : SecondSaddle E y U) (Z : SecondSaddle E.reverse z V)
    (hl : L = t) (hb : B = 2*t) (hr : r = 5*t) (hu : U = t) (hv : V = L)
    (hw : 0 < Module.finrank ℝ (weightSpace G w (σ*(3*t)))) : w ≠ P ∧ w ≠ y ∧ w ≠ z := by
  obtain ⟨v,hv',hw'⟩ := unit_of_weight_rank hw
  have ht := E.saddle.pos
  have hs := E.nonzero
  refine ⟨?_,?_,?_⟩
  · intro he
    subst w
    rcases E.first.mem (unit_nonzero hv') hw' with e|e|e <;>
      linarith only [mul_left_cancel₀ hs e,ht,hr,hl,hb]
  · intro he
    subst w
    rcases Y.triple.mem (unit_nonzero hv') hw' with e|e|e
    · rw [← mul_neg] at e
      linarith only [mul_left_cancel₀ hs e,ht,hb]
    · linarith only [mul_left_cancel₀ hs e,ht,hb,hl]
    linarith only [mul_left_cancel₀ hs e,ht,hu]
  intro he
  subst w
  rcases Z.triple.mem (unit_nonzero hv') hw' with e|e|e
  · rw [neg_mul,neg_neg] at e
    linarith only [mul_left_cancel₀ hs e,ht,hr,hl]
  · rw [neg_mul,← mul_neg] at e
    linarith only [mul_left_cancel₀ hs e,ht,hb,hl]
  rw [neg_mul,← mul_neg] at e
  linarith only [mul_left_cancel₀ hs e,ht,hv,hl]

omit [ConnectedSpace M] [NeZero n] [SigmaCompactSpace M] [CompactSpace M] in
theorem Triple.two_more (D : Triple G w a b c)
    (hs : 0 < Module.finrank ℝ (weightSpace G w s))
    (hk : 0 < Module.finrank ℝ (weightSpace G w k))
    (hs' : s ≠ a) (hk' : k ≠ a) (hne : s ≠ k) : Triple G w a s k := by
  rcases D.adjoin hs' hs with e|e <;> rcases D.adjoin hk' hk with g|g
  · exact (hne (e.trans g.symm)).elim
  · rwa [e,g]
  · rw [e,g]; exact D.flip
  exact (hne (e.trans g.symm)).elim

theorem five_shift (ht : 0 < t) (hc : c ≤ t) (ha : t ≤ |c|)
    (he : Real.cos ((c-5*t)*(2*Real.pi/(3*t))) = 1) : c < 0 ∧ -c ≠ 3*t := by
  have hp : 0 < 3*t := by positivity
  constructor
  · by_contra! hh
    rw [abs_of_nonneg hh] at ha
    have hu : |c-5*t| = 4*t := by
      rw [abs_of_neg (by linarith only [ht,hc] : c-5*t < 0)]
      linarith only [hc,ha]
    rcases small_turn hp (show |c-5*t| < 2*(3*t) by linarith only [hu,ht]) he with e|e
    · rw [e,abs_zero] at hu
      linarith only [ht,hu]
    linarith only [ht,e,hu]
  intro hh
  have h₀ := (angle_at_period hp (.inr (abs_of_pos hp))).1
  rw [show c-5*t = -(5*t) - 3*t by linarith only [hh],cos_turn_diff h₀,neg_mul,Real.cos_neg] at he
  have hu : |5*t| = 5*t := abs_of_pos (by positivity)
  rcases small_turn hp (show |5*t| < 2*(3*t) by linarith only [hu,ht]) he with e|e <;>
    linarith only [ht,e,hu]


end Soliton
end AncientKRF
end
