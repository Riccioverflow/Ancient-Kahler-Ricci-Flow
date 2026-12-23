import KRFRank.RepeatedEnds

/-! # One-sided returning weights over an endpoint -/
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

/-- A point where only nonnegative oriented weights return, on the
component of the upper endpoint. -/
structure OneWay (E : SixAxis H P Q σ) (x : M) (c : ℝ) : Prop where
  critical : gradFun G f x = 0
  ne : x ≠ P
  pos : 0 < c
  fixed : Q ∈ fixedComponent (action h.kahler f (2*Real.pi/c)) x
  sign : ReturnSign G x (2*Real.pi/c) σ

variable {E : SixAxis H P Q σ}

theorem OneWay.unique (D : OneWay E x c) (D' : OneWay E y c) : y = x :=
  D.sign.agree D'.sign h E.nonzero D.critical D'.critical D.fixed D'.fixed
    (H.nondegenerate_six E.dim D.critical)

theorem OneWay.avoid (D : OneWay E x c) :
    Real.cos (r*(2*Real.pi/c)) ≠ 1 := by
  intro hr
  have hm : P ∈ fixedComponent (action h.kahler f (2*Real.pi/c)) x := by
    unfold fixedComponent
    rw [connectedComponentIn_eq D.fixed]
    exact h.fixed_lift E.upper D.pos H.pos.ne' hr (by rw [abs_of_pos H.pos]; exact E.reverse.same)
  exact (E.lt D.ne).not_ge (D.sign.bound h E.nonzero D.critical hm)

theorem SixAxis.one_way (E : SixAxis H P Q σ)
    (hx : gradFun G f x = 0) (hp : x ≠ P) (hq : x ≠ Q)
    (X : DominantWeight G x s) (hs : 0 < σ*s) :
    OneWay E x |s| ∧ 0 < Module.finrank ℝ (weightSpace G Q (-σ*|s|)) := by
  have ht := abs_pos.mpr X.ne
  have he : σ*|s| = s := by
    rw [← E.mag s,abs_of_pos hs,E.twice]
  obtain ⟨hm,hr⟩ := X.link H hx E.upper
    (by rw [← he]; exact E.strict ht hq) (by rw [← he]; exact E.maximum ht)
  refine ⟨⟨hx,hp,ht,hm,?_⟩,by rwa [neg_mul,he]⟩
  intro w b hw hb hret
  have hl := X.sign w b hw hb hret
  have he' : 0 ≤ |s| * (σ*b) := by rwa [← mul_assoc,mul_comm |s| σ,he]
  exact le_of_mul_le_mul_left (by rw [mul_zero]; exact he') ht

theorem RepeatedEnds.one_way (D : RepeatedEnds H P Q σ a c)
    (hx : gradFun G f x = 0) (hp : x ≠ P) (hq : x ≠ Q)
    (X : DominantWeight G x s) (hs : 0 < σ*s) (hr : |s| < r) :
    OneWay D.axis x c := by
  obtain ⟨Y,hh⟩ := D.axis.one_way hx hp hq X hs
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank hh
  rcases D.reverse.weights _ _ (unit_nonzero hv) hw with e|e
  · simpa only [mul_left_cancel₀ (neg_ne_zero.mpr D.axis.nonzero) e] using Y
  exact (hr.ne (mul_left_cancel₀ (neg_ne_zero.mpr D.axis.nonzero) e)).elim

theorem RepeatedEnds.saddle (D : RepeatedEnds H P Q σ a c)
    (hx : gradFun G f x = 0) (hp : x ≠ P) (hq : x ≠ Q) :
    (∃ t, SymmetricSaddle G x t ∧ CriticalPeriod G f t) ∨
      OneWay D.axis x c ∨ OneWay D.axis.reverse x a := by
  obtain ⟨hl,hu⟩ := D.axis.interior hp hq
  rcases H.saddle_cases hx hl hu with ⟨t,X⟩|⟨s,X,hs⟩
  · exact .inl ⟨t,X,X.period H hx D.axis.upper (D.axis.gt hq)
      (fun y => (D.axis.range y).2) D.reverse.weights⟩
  right
  rcases (mul_ne_zero D.axis.nonzero X.ne).lt_or_gt with h'|h'
  · exact .inr (D.reverse.one_way hx hq hp X (by rw [neg_mul]; exact neg_pos.mpr h') hs)
  exact .inl (D.one_way hx hp hq X h' hs)


end Soliton
end AncientKRF
end
