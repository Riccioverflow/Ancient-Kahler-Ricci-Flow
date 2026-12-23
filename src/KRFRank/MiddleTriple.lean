import KRFRank.SixSpectrum

/-! # The two intermediate weight triples determined by the two endpoint spectra -/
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

/-- A saddle having the three weights obtained by descending from the
second largest endpoint speed without further turns. -/
structure MiddleTriple (D : SixSpectrum H P Q σ a b c d) (x : M) : Prop where
  critical : gradFun G f x = 0
  low : x ≠ P
  high : x ≠ Q
  weights : Triple G x (σ*(-b)) (σ*c) (σ*(a-b))

variable {D : SixSpectrum H P Q σ a b c d}

omit [NeZero n] [ConnectedSpace M] in
theorem SixSpectrum.bounds (D : SixSpectrum H P Q σ a b c d) :
    0 < b ∧ b < r ∧ 0 < d ∧ d < r ∧ d-c = b-a := by
  exact ⟨D.left.trans D.mid,by linarith only [D.inner,D.right],D.right.trans D.reverse.mid,
    by linarith only [D.outer,D.left],by linarith only [D.outer,D.inner]⟩

omit [NeZero n] [ConnectedSpace M] in
theorem MiddleTriple.value (X : MiddleTriple D x) :
    σ*(3-f x) = 2*(-b+c+(a-b)) := by
  rw [X.weights.value h D.axis.dim X.critical]
  rcases D.axis.sign with e|e <;> rw [e] <;> ring

omit [NeZero n] [ConnectedSpace M] in
theorem MiddleTriple.distinct (X : MiddleTriple D x) (Y : MiddleTriple D.reverse y) :
    x ≠ y := by
  intro e
  have hi := Y.value
  rw [← e,neg_mul] at hi
  linarith only [hi,X.value,D.bounds.2.2.2.2,D.mid]

theorem SixSpectrum.large (D : SixSpectrum H P Q σ a b c d) (hl : c < b) :
    (a = c ∧ P ∈ fixedComponent (action h.kahler f (2*Real.pi/b)) Q) ∨
      ∃ x, MiddleTriple D x := by
  rcases D.axis.large_launch D.bounds.1 D.right D.inner hl (.inl D.mid.le) D.first with
    ⟨hm,hr⟩|⟨x,s,hx,hp,hq,_,X,hs⟩
  · left
    refine ⟨?_,hm⟩
    obtain ⟨v,hv,hw⟩ := unit_of_weight_rank hr
    rw [mul_neg,← neg_mul] at hw
    have hn := neg_ne_zero.mpr D.axis.nonzero
    rcases D.last.mem (unit_nonzero hv) hw with e|e|e
    · linarith only [mul_left_cancel₀ hn e,D.outer,D.inner]
    · exact (hl.ne (mul_left_cancel₀ hn e).symm).elim
    exact (D.bounds.2.1.ne (mul_left_cancel₀ hn e)).elim
  have he := hs.resolve_right (fun h => D.mid.not_ge h.1)
  exact .inr ⟨x,hx,hp,hq,he ▸ X⟩

omit [ConnectedSpace M] [NeZero n] in
theorem MiddleTriple.term (X : MiddleTriple D x) :
    (3-f x) / coeff G x 3 = 2*(-b+c+(a-b))/(-b*c*(a-b)) :=
  D.axis.term X.critical X.weights

omit [ConnectedSpace M] [NeZero n] in
theorem MiddleTriple.product (X : MiddleTriple D x) :
    coeff G x 3 = σ*(-b*c*(a-b)) := by
  rw [X.weights.product]
  rcases D.axis.sign with e|e <;> rw [e] <;> ring


end Soliton
end AncientKRF
end
