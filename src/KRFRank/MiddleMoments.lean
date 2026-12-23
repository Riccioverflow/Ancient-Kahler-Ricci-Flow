import KRFRank.DirectedSaddle
import KRFRank.CanonicalTerms

/-! # The two middle spectra exhaust the linear moment and cancel the fourth -/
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

theorem SymmetricSaddle.linear (X : SymmetricSaddle G x t) (H : FastSlice h p q r)
    (hn : n = 6) (hx : gradFun G f x = 0) :
    (3-f x)/coeff G x 3 = -(2/t^2) := by
  have ht := X.pos
  have hp := X.plus
  have hm := X.minus
  obtain ⟨s,U⟩ := h.pair_triple hn (x := x) (a := t) (b := -t)
    (by omega) (by omega) (by linarith only [ht])
  have hs : s ≠ 0 := by
    intro he
    have hl := U.swap.first
    rw [he,H.nondegenerate_six hn hx] at hl
    exact lt_irrefl _ hl
  rw [U.value h hn hx,U.product]
  field_simp
  ring

theorem SymmetricSaddle.negative (X : SymmetricSaddle G x t) (H : FastSlice h p q r)
    (hn : n = 6) (hx : gradFun G f x = 0) :
    (3-f x)/coeff G x 3 < 0 := by
  rw [X.linear H hn hx]
  have ht := X.pos
  exact neg_lt_zero.mpr (by positivity)

theorem MiddleTriple.other_directed (X : MiddleTriple D x) (Y : MiddleTriple D.reverse y)
    (hz : z ≠ x) (hz' : z ≠ y) (W : DirectedSaddle D.axis z t) : False := by
  rcases W.candidates (D := D) with e|e
  · subst t
    exact hz (X.catch_small W)
  subst t
  exact hz' (Y.catch_large (D := D) W)

omit [NeZero n] [ConnectedSpace M] in
theorem MiddleTriple.twice (X : MiddleTriple D x) : MiddleTriple D.reverse.reverse x := by
  refine ⟨X.critical,X.low,X.high,?_⟩
  rw [neg_neg]
  exact X.weights

theorem MiddleTriple.others (X : MiddleTriple D x) (Y : MiddleTriple D.reverse y)
    (hz : gradFun G f z = 0) (hp : z ≠ P) (hq : z ≠ Q)
    (hz₁ : z ≠ x) (hz₂ : z ≠ y) : (3-f z)/coeff G z 3 < 0 := by
  rcases D.axis.saddles hz hp hq with ⟨t,Z⟩|⟨t,Z⟩|⟨t,Z⟩
  · exact Z.negative H D.axis.dim hz
  · exact (X.other_directed Y hz₁ hz₂ Z).elim
  exact (Y.other_directed X.twice hz₂ hz₁ Z).elim

omit [ConnectedSpace M] [NeZero n] in
theorem SixAxis.fourth_term (E : SixAxis H P Q σ) (hx : gradFun G f x = 0)
    (T : Triple G x (σ*a) (σ*b) (σ*c)) :
    (3-f x)^4 / coeff G x 3 = σ*((2*(a+b+c))^4/(a*b*c)) := by
  rw [T.value h E.dim hx,T.product]
  rcases E.sign with e|e <;> rw [e] <;> ring

omit [ConnectedSpace M] [NeZero n] in
theorem MiddleTriple.cancellation (X : MiddleTriple D x) (Y : MiddleTriple D.reverse y) :
    ((3-f P)/coeff G P 3 + (3-f Q)/coeff G Q 3 +
      ((3-f x)/coeff G x 3 + (3-f y)/coeff G y 3) = 0) ∧
    ((3-f P)^4/coeff G P 3 + (3-f Q)^4/coeff G Q 3 +
      ((3-f x)^4/coeff G x 3 + (3-f y)^4/coeff G y 3) = 0) := by
  obtain ⟨h₁,h₂⟩ := canonical_terms D.left D.mid D.right D.outer D.inner
  constructor
  · rw [D.axis.term D.axis.lower D.first,D.axis.reverse.term D.axis.upper D.last,
      X.term,Y.term]
    exact h₁
  rw [D.axis.fourth_term D.axis.lower D.first,D.axis.reverse.fourth_term D.axis.upper D.last,
    D.axis.fourth_term X.critical X.weights,D.axis.reverse.fourth_term Y.critical Y.weights]
  rw [neg_mul σ,neg_mul σ,← sub_eq_add_neg,← sub_eq_add_neg,← mul_sub,← mul_sub,← mul_add,h₂,mul_zero]


end Soliton
end AncientKRF
end
