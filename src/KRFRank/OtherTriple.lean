import KRFRank.UpperPair

/-! # The alternative spectrum forced at the smaller of two large weights -/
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

structure OtherTriple (U : UpperPair D x) (y : M) : Prop where
  saddle : DirectedSaddle D.axis.reverse y a
  different : y ≠ x
  weights : Triple G y (σ*(-a)) (σ*(b-a)) (σ*(d-a))

theorem UpperPair.other (U : UpperPair D x) : ∃ y, OtherTriple U y := by
  have ha := D.left
  have hd := U.order
  have h₀ := D.outer
  have h₁ := D.inner
  obtain ⟨y,hy,hp,_,l,s,t,Y,h₂,h₃,h₄⟩ := D.axis.launch ha D.first.swap
  obtain ⟨hl,_,hl'⟩ := D.axis.weight_bounds hy Y.first
  have he : l = -a := by
    rcases h₂.two (by linarith only [hl,h₀,hd]) with e|e
    · exact (hl' (by linarith only [e])).elim
    linarith only [e]
  subst l
  have W := U.force hy hp Y.first
  have hq := W.side.ne
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank Y.right
  have ht := W.bound _ _ (unit_nonzero hv) hw
  rw [D.axis.mag,abs_le] at ht
  have et : t = d-a := by
    rcases h₄.two (by linarith only [ht.1,h₀,hd]) with e|e
    · have htd : t = d := by linarith only [e,h₀]
      have hm := Y.right
      have hk := Y.first
      rw [htd] at hm
      apply False.elim
      apply U.middle.no_both (y := y)
      apply D.reverse.pin hy hq hp
      · rw [neg_mul_neg]
        exact hm
      rw [neg_mul,← mul_neg]
      exact hk
    linarith only [e,h₀]
  have hs : 0 < s := by
    rcases D.axis.positive hy hq Y with h|h|h
    · linarith only [h,ha]
    · exact h
    linarith only [h,et,hd]
  have es : s = b-a := by
    rcases h₃.two (by linarith only [hd,h₀,h₁,D.right,hs,ha]) with e|e
    · exact e
    linarith only [e,hs,h₀,h₁,D.right,hd]
  subst s
  subst t
  exact ⟨y,W,fun e => U.missing (.inr e) Y.first,Y⟩

variable {V : OtherTriple U y}

omit [NeZero n] [ConnectedSpace M] [SigmaCompactSpace M] in
theorem OtherTriple.critical (V : OtherTriple U y) : gradFun G f y = 0 := V.saddle.side.critical

omit [SigmaCompactSpace M] in
theorem OtherTriple.remaining (V : OtherTriple U y) (hz : gradFun G f z = 0)
    (hp : z ≠ P) (hq : z ≠ Q) (hx : z ≠ x) (hy : z ≠ y) :
    (∃ t, SymmetricSaddle G z t) ∨ DirectedSaddle D.axis z d := by
  rcases U.middle.remaining hz hp hq hx with Z|Z|Z
  · exact .inl Z
  · exact .inr Z
  exact (hy (V.saddle.side.unique Z.side)).elim


end Soliton
end AncientKRF
end
