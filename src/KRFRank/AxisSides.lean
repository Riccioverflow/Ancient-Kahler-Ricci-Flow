import KRFRank.Uncancelled

/-! # Signs on the two fixed components of a saddle with prescribed weights -/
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

omit [ConnectedSpace M] [NeZero n] in
theorem angle (E : SixAxis H P Q σ) (b t : ℝ) :
    Real.cos (σ*b*t) = Real.cos (b*t) := by
  rcases E.sign with e|e <;> simp [e]

theorem side (E : SixAxis H P Q σ) (hx : gradFun G f x = 0) (hp : x ≠ P)
    (D : Triple G x (σ*c) (σ*b) (σ*s)) (hc : 0 < c)
    (hb : b ≤ c) (hs : s ≤ c)
    (hb' : Real.cos (b*(2*Real.pi/c)) = 1 → 0 ≤ b)
    (hs' : Real.cos (s*(2*Real.pi/c)) = 1 → 0 ≤ s) : OneWay E x c := by
  refine ⟨hx,hp,hc,(E.arrive hc hx D hb hs).1,?_⟩
  intro v d hv hd ht
  rcases D.mem hv hd with e|e|e <;> rw [e,E.twice] <;> rw [e,E.angle] at ht
  · exact hc.le
  · exact hb' ht
  exact hs' ht

theorem backward (E : SixAxis H P Q σ) (hx : gradFun G f x = 0) (hq : x ≠ Q)
    (D : Triple G x (σ*(-a)) (σ*c) (σ*s)) (ha : 0 < a)
    (hc : 0 < c) (ho : c < a) (hl : -a ≤ s) (hu : s ≤ c) :
    OneWay E.reverse x a := by
  have H' : Triple G x (-σ*a) (-σ*(-c)) (-σ*(-s)) := by
    simpa only [neg_mul_neg,neg_mul,mul_neg,neg_neg] using D
  apply E.reverse.side hx hq H' ha (by linarith only [ha,hc]) (by linarith only [hl])
  · intro ht
    have h₁ := speed_bound ha (neg_ne_zero.mpr hc.ne') ht
    rw [abs_neg,abs_of_pos hc] at h₁
    exact (ho.not_ge h₁).elim
  intro ht
  by_contra! h'
  have h₁ := speed_bound ha h'.ne ht
  rw [abs_of_neg h'] at h₁
  linarith only [ho,hu,h₁]

theorem forward (E : SixAxis H P Q σ) (hx : gradFun G f x = 0) (hp : x ≠ P)
    (D : Triple G x (σ*(-a)) (σ*c) (σ*s)) (ha : 0 < a)
    (hc : 0 < c) (he : a+c = r) (hs : s ≤ c)
    (hr : Real.cos (r*(2*Real.pi/c)) ≠ 1)
    (hs' : Real.cos (s*(2*Real.pi/c)) = 1 → 0 ≤ s) : OneWay E x c := by
  refine E.side hx hp D.swap hc (by linarith only [ha,hc]) hs ?_ hs'
  intro ht
  rw [neg_mul,Real.cos_neg] at ht
  apply False.elim
  apply hr
  rw [← cos_turn_diff (s := r) (angle_at_period hc (.inr (abs_of_pos hc))).1,
    show r-c = a by linarith only [he],ht]

end SixAxis


end Soliton
end AncientKRF
end
