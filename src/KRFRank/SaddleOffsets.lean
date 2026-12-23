import KRFRank.SecondSaddle
import KRFRank.FourOffsets

/-! # Contributions and excluded fixed components for a complementary pair -/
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
theorem SixEnds.offset (E : SixEnds H P Q x σ t L B) :
    fourthCorrection t (3-f P) (coeff G P 3) = σ * endOffset t L B r := by
  have hf : 3-f P = σ*(2*(r+L+B)) := by rw [← E.first_value,E.twice]
  have hd : coeff G P 3 = σ*(r*L*B) := by
    rw [E.first.product]
    rcases E.sign with e|e <;> rw [e] <;> ring
  rw [hf,hd]
  unfold endOffset fourthCorrection
  rcases E.sign with e|e <;> rw [e] <;> ring

omit [ConnectedSpace M] [NeZero n] [SigmaCompactSpace M] in
theorem SecondSaddle.offset (Y : SecondSaddle E y U) (he : U = r-B) :
    fourthCorrection t (3-f y) (coeff G y 3) = σ * middleOffset t L B r := by
  have hf : 3-f y = -(σ*(2*(B+(B-L)-U))) := by rw [← Y.value,E.twice,neg_sub]
  rw [hf,Y.product,he]
  unfold middleOffset fourthCorrection
  rcases E.sign with e|e
  · rw [e]; ring
  simp only [e,neg_one_mul,neg_neg,div_neg]

omit [SigmaCompactSpace M] in
theorem SecondSaddle.away (Y : SecondSaddle E y U)
    (hz : gradFun G f z = 0) (hh : σ*f P < σ*f z)
    (hz' : z ∈ fixedComponent (action h.kahler f (2*Real.pi/L)) P)
    (hw : gradFun G f w = 0) (hwp : w ≠ P) (hwy : w ≠ y) (hwz : w ≠ z) :
    Away E w := by
  intro s hs ht hm
  rcases hs with e|e
  · subst s
    exact hwz (E.fast_unique ht E.first.swap.first hz hh hz' hw (E.left_strict hwp) hm)
  subst s
  exact hwy (E.fast_unique ht E.first.right Y.critical Y.above Y.from_lower hw (E.left_strict hwp) hm)

omit [ConnectedSpace M] [NeZero n] [SigmaCompactSpace M] in
theorem SecondSaddle.cancellation (Y : SecondSaddle E y U) (Z : SecondSaddle E.reverse z V)
    (hu : U = r-B) (hv : V = L) :
    fourthCorrection t (3-f P) (coeff G P 3) + fourthCorrection t (3-f Q) (coeff G Q 3) +
      (fourthCorrection t (3-f y) (coeff G y 3) + fourthCorrection t (3-f z) (coeff G z 3)) = 0 := by
  rw [E.offset,E.reverse.offset,Y.offset hu,Z.offset (by rw [hv]; ring)]
  linear_combination σ * four_offsets t E.base.2.1 E.order E.base.2.2.2

omit [NeZero n] [ConnectedSpace M] [SigmaCompactSpace M] in
theorem SecondSaddle.distinct (Y : SecondSaddle E y U) : y ≠ P ∧ y ≠ Q :=
  ⟨fun e => Y.above.ne (by rw [e]),fun e => Y.below.ne (by rw [e])⟩


end Soliton
end AncientKRF
end
