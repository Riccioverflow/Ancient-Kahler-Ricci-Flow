import KRFRank.NoHalf

/-! # Orienting the spectrum and locating the saddle of the smaller slow weight -/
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

/-- Orient the potential so that both slow weights exceed half of the maximum. -/
structure UpperPair (D : SixSpectrum H P Q σ a b c d) (x : M) : Prop where
  middle : MiddleTriple D x
  order : d < a

theorem FastSlice.upper_pair (H : FastSlice h p q r) (hn : n = 6) :
    ∃ (P Q x : M) (σ a b c d : ℝ) (D : SixSpectrum H P Q σ a b c d), UpperPair D x := by
  obtain ⟨a,b,c,d,D⟩ := H.spectrum_six hn
  rcases D.one_small with he|he
  · obtain ⟨x,X⟩ := D.reverse.from_large (by linarith only [D.mid,he,D.reverse.mid])
    exact ⟨q,p,x,-1,c,d,a,b,D.reverse,X,he.lt_of_ne X.no_half.symm⟩
  obtain ⟨x,X⟩ := D.from_large (by linarith only [D.mid,he,D.reverse.mid])
  exact ⟨p,q,x,1,a,b,c,d,D,X,he.lt_of_ne X.no_half.symm⟩

omit [SigmaCompactSpace M] [ConnectedSpace M] [NeZero n] in
theorem UpperPair.speeds (U : UpperPair D x) :
    0 < b-a ∧ b-a < d ∧ c < d ∧ d < a ∧ a < b ∧ b < r :=
  ⟨sub_pos.mpr D.mid,by linarith only [D.bounds.2.2.2.2,D.right],D.reverse.mid,
    U.order,D.mid,D.bounds.2.1⟩

omit [SigmaCompactSpace M] [ConnectedSpace M] [NeZero n] in
theorem UpperPair.missing (U : UpperPair D x) (hy : y = Q ∨ y = x) :
    ¬ 0 < Module.finrank ℝ (weightSpace G y (σ*(-a))) := by
  intro hr
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank hr
  have hn := D.axis.nonzero
  rcases hy with e|e
  · subst y
    rw [mul_neg,← neg_mul] at hw
    rcases D.last.mem (unit_nonzero hv) hw with g|g|g <;>
      linarith only [mul_left_cancel₀ (neg_ne_zero.mpr hn) g,U.order,D.reverse.mid,D.outer,D.bounds.2.2.1]
  subst y
  rcases U.middle.weights.mem (unit_nonzero hv) hw with g|g|g <;>
    linarith only [mul_left_cancel₀ hn g,D.mid,D.left,D.right,U.speeds.2.1,U.order]

omit [SigmaCompactSpace M] in
theorem UpperPair.force (U : UpperPair D x)
    (hy : gradFun G f y = 0) (hp : y ≠ P)
    (hr : 0 < Module.finrank ℝ (weightSpace G y (σ*(-a)))) :
    DirectedSaddle D.axis.reverse y a := by
  have hq : y ≠ Q := fun e => U.missing (.inl e) hr
  have hne : y ≠ x := fun e => U.missing (.inr e) hr
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank hr
  rcases U.middle.remaining hy hp hq hne with ⟨t,Y⟩|W|W
  · have hl := Y.bound _ _ (unit_nonzero hv) hw
    rw [D.axis.mag,abs_neg,abs_of_pos D.left] at hl
    linarith only [hl,U.order,D.outer,D.axis.symmetric_bound hy hp hq Y]
  · have hl := W.bound _ _ (unit_nonzero hv) hw
    rw [D.axis.mag,abs_neg,abs_of_pos D.left] at hl
    exact (U.order.not_ge hl).elim
  exact W


end Soliton
end AncientKRF
end
