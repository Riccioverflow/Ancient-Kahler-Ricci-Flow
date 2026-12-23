import KRFRank.LinearSix

/-! # The oriented endpoints in real dimension six -/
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

theorem ReturnSign.agree (hs : ReturnSign G x t σ) (hs' : ReturnSign G y t σ)
    (h : StrictShrinker G J f) (hn : σ ≠ 0)
    (hx : gradFun G f x = 0) (hy : gradFun G f y = 0)
    (h₁ : z ∈ fixedComponent (action h.kahler f t) x)
    (h₂ : z ∈ fixedComponent (action h.kahler f t) y)
    (hz : Module.finrank ℝ (weightSpace G x 0) = 0) : y = x := by
  have hm : y ∈ fixedComponent (action h.kahler f t) x := by
    unfold fixedComponent
    rw [connectedComponentIn_eq h₁,← connectedComponentIn_eq h₂]
    exact fixed_mem (action_fixed h.kahler hy _)
  exact hs.unique_minimum h hn hx hm
    (hs'.bound h hn hy (fixed_flip (action_fixed h.kahler hx _) hm)) hz

structure SixAxis (H : FastSlice h p q r) (P Q : M) (σ : ℝ) : Prop where
  dim : n = 6
  order : (σ = 1 ∧ P = p ∧ Q = q) ∨ (σ = -1 ∧ P = q ∧ Q = p)

namespace SixAxis

omit [NeZero n] [ConnectedSpace M] in
theorem reverse (E : SixAxis H P Q σ) : SixAxis H Q P (-σ) := by
  refine ⟨E.dim,?_⟩
  rcases E.order with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩ <;> simp [e]

omit [NeZero n] [ConnectedSpace M] in
theorem sign (E : SixAxis H P Q σ) : σ = 1 ∨ σ = -1 := E.order.imp And.left And.left

omit [NeZero n] [ConnectedSpace M] in
theorem nonzero (E : SixAxis H P Q σ) : σ ≠ 0 := by
  rcases E.sign with e|e <;> norm_num [e]

omit [NeZero n] [ConnectedSpace M] in
theorem mag (E : SixAxis H P Q σ) (a : ℝ) : |σ*a| = |a| := by
  rcases E.sign with e|e <;> simp [e]

omit [NeZero n] [ConnectedSpace M] in
theorem twice (E : SixAxis H P Q σ) (a : ℝ) : σ*(σ*a) = a := by
  rcases E.sign with e|e <;> simp [e]

omit [NeZero n] [ConnectedSpace M] in
theorem lower (E : SixAxis H P Q σ) : gradFun G f P = 0 := by
  rcases E.order with ⟨_,rfl,_⟩|⟨_,rfl,_⟩
  · exact H.lower
  exact H.upper

omit [NeZero n] [ConnectedSpace M] in
theorem upper (E : SixAxis H P Q σ) : gradFun G f Q = 0 := E.reverse.lower

omit [NeZero n] [ConnectedSpace M] in
theorem range (E : SixAxis H P Q σ) (y : M) : σ*f P ≤ σ*f y ∧ σ*f y ≤ σ*f Q := by
  rcases E.order with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · simpa using H.range y
  simpa using (H.range y).symm

omit [NeZero n] [ConnectedSpace M] in
theorem same (E : SixAxis H P Q σ) :
    Q ∈ fixedComponent (action h.kahler f (2*Real.pi/r)) P := by
  rcases E.order with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
  · exact H.same
  exact fixed_flip (action_fixed h.kahler H.lower _) H.same

omit [NeZero n] [ConnectedSpace M] in
theorem gap (E : SixAxis H P Q σ) : σ*f P < σ*f Q := by
  rcases E.order with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simpa using H.gap

theorem lt (E : SixAxis H P Q σ) (he : x ≠ P) : σ*f P < σ*f x := by
  refine (E.range x).1.lt_of_ne (fun e => he (H.isolated_extreme ?_
    (H.nondegenerate_six E.dim E.lower) (mul_left_cancel₀ E.nonzero e.symm)))
  rcases E.order with ⟨_,rfl,_⟩|⟨_,rfl,_⟩
  · exact .inl fun y => (H.range y).1
  exact .inr fun y => (H.range y).2

theorem gt (E : SixAxis H P Q σ) (he : x ≠ Q) : σ*f x < σ*f Q := by
  simpa using E.reverse.lt he

theorem interior (E : SixAxis H P Q σ) (hp : x ≠ P) (hq : x ≠ Q) :
    f p < f x ∧ f x < f q := by
  have hh := And.intro (E.lt hp) (E.gt hq)
  rcases E.order with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · simpa using hh
  simpa using hh.symm

end SixAxis


end Soliton
end AncientKRF
end
