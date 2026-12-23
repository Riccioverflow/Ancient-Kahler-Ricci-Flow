import KRFRank.AxisStep

/-! # A weight above half the maximal speed forces two of the three target weights -/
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

namespace SixAxis

theorem large_launch (E : SixAxis H P Q σ)
    (ha : 0 < a) (hc : 0 < c) (he : a+c = r) (ho : c < a)
    (hbr : b ≤ a ∨ b = r) (D : Triple G P (σ*a) (σ*b) (σ*r)) :
    (P ∈ fixedComponent (action h.kahler f (2*Real.pi/a)) Q ∧
      0 < Module.finrank ℝ (weightSpace G Q (σ*(-a)))) ∨
    ∃ x s, gradFun G f x = 0 ∧ x ≠ P ∧ x ≠ Q ∧
      P ∈ fixedComponent (action h.kahler f (2*Real.pi/a)) x ∧
      Triple G x (σ*(-a)) (σ*c) (σ*s) ∧
      (s = b-a ∨ (a ≤ b ∧ s = b-2*a)) := by
  obtain ⟨x,hx,hp,hm,u,v,w,X,hu,hv,hw⟩ := E.launch ha D
  obtain ⟨h₀,_,hne⟩ := E.weight_bounds hx X.first
  have eq : u = -a := by
    rcases hu.two (by linarith only [h₀,he,ho]) with e|e
    · exact (hne (by linarith only [e])).elim
    linarith only [e]
  subst u
  by_cases hx' : x = Q
  · subst x
    exact .inl ⟨hm,X.first⟩
  right
  have step {l s : ℝ} (h₁ : l ≤ r) (h₂ : WeightDrop a l s) (h₃ : 0 < s) :
      s = l-a := by
    rcases h₂.two (by linarith only [he,ho,h₁,h₃,ha]) with h|h
    · exact h
    linarith only [h,h₁,h₃,he,ho]
  have ht : ∃ s, Triple G x (σ*(-a)) (σ*c) (σ*s) ∧ WeightDrop a b s := by
    rcases E.positive hx hx' X with h|h|h
    · linarith only [h,ha]
    · have eq : b = r := hbr.resolve_left (by linarith only [h,hv.gap])
      subst b
      have ev : v = c := by linarith only [step le_rfl hv h,he]
      subst v
      exact ⟨w,X,hw⟩
    have ew : w = c := by linarith only [step le_rfl hw h,he]
    subst w
    exact ⟨v,X.flip,hv⟩
  obtain ⟨s,Y,hs⟩ := ht
  have hl := E.width hx hp hx' Y.swap.first Y.right
  have hbr' : b ≤ r := hbr.elim (fun h => by linarith only [h,he,hc]) Eq.le
  refine ⟨x,s,hx,hp,hx',hm,Y,?_⟩
  rcases hs.two (by linarith only [hl,hbr',he,ho]) with h|h
  · exact .inl h
  exact .inr ⟨by linarith only [h,hl,he],h⟩

end SixAxis


end Soliton
end AncientKRF
end
