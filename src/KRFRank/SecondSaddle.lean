import KRFRank.SecondData

/-! # The two distinguished saddles and the jump in a noncomplementary case -/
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

structure SecondSaddle (_E : SixEnds H P Q x σ t L B) (y : M) (u : ℝ) : Prop where
  critical : gradFun G f y = 0
  above : σ*f P < σ*f y
  below : σ*f y < σ*f Q
  from_lower : y ∈ fixedComponent (action h.kahler f (2*Real.pi/B)) P
  from_upper : y ∈ fixedComponent (action h.kahler f (2*Real.pi/u)) Q
  speeds : u = t ∨ u = r-B
  triple : Triple G y (-(σ*B)) (σ*(L-B)) (σ*u)

theorem SixEnds.second_saddle (E : SixEnds H P Q x σ t L B) :
    ∃ y u, SecondSaddle E y u := by
  obtain ⟨y,hy,hp,hq,hm,h₁,h₂⟩ := E.second_hit
  obtain ⟨u,hu,htr,hm'⟩ := E.second_data hy hp hq h₁ h₂
  exact ⟨y,u,hy,hp,hq,hm,hm',hu,htr⟩

variable {E : SixEnds H P Q x σ t L B} {U V : ℝ}

omit [ConnectedSpace M] [NeZero n] [SigmaCompactSpace M] in
theorem SecondSaddle.pos (Y : SecondSaddle E y U) : 0 < U := by
  rcases Y.speeds with h|h <;> linarith only [E.base.1,E.high,h]

omit [ConnectedSpace M] [NeZero n] [SigmaCompactSpace M] in
theorem SecondSaddle.value (Y : SecondSaddle E y U) :
    σ*(f y-3) = 2*(B+(B-L)-U) := by
  rw [Y.triple.value h E.dim Y.critical]
  rcases E.sign with e|e <;> rw [e] <;> ring

omit [ConnectedSpace M] [NeZero n] [SigmaCompactSpace M] in
theorem SecondSaddle.product (Y : SecondSaddle E y U) :
    coeff G y 3 = σ*(B*(B-L)*U) := by
  rw [Y.triple.product]
  rcases E.sign with e|e <;> rw [e] <;> ring

omit [ConnectedSpace M] [NeZero n] [SigmaCompactSpace M] in
theorem SecondSaddle.ne (Y : SecondSaddle E y U) (Z : SecondSaddle E.reverse z V) : y ≠ z := by
  intro e
  have hp : 0 < B*(B-L)*U := mul_pos (mul_pos E.base.2.2.1 (sub_pos.mpr E.order)) Y.pos
  have hq : 0 < (r-L)*(r-L-(r-B))*V := mul_pos
    (mul_pos E.reverse.base.2.2.1 (sub_pos.mpr E.reverse.order)) Z.pos
  have h₀ := Y.product
  rw [e,Z.product,neg_mul,← mul_neg] at h₀
  linarith only [hp,hq,mul_left_cancel₀ E.nonzero h₀]

omit [SigmaCompactSpace M] in
theorem SecondSaddle.large_gap (Y : SecondSaddle E y U) (hne : U ≠ r-B) :
    U = t ∧ 2*B+t ≤ r := by
  have he := Y.speeds.resolve_right hne
  have ht : t < r-B := E.high.lt_of_ne (fun e => hne (he.trans e))
  obtain ⟨k,hk⟩ := h.return_trace E.base.2.2.1 E.lower Y.critical Y.from_lower
  have hh : ∃ j : ℤ, r-t = j*B := by
    have hv := Y.value
    rw [he] at hv
    have hf := E.first_value
    rcases E.sign with h|h
    · refine ⟨k-3,?_⟩
      rw [h] at hv hf
      push_cast
      linarith only [hv,hf,hk]
    refine ⟨-k-3,?_⟩
    rw [h] at hv hf
    push_cast
    linarith only [hv,hf,hk]
  obtain ⟨j,hj⟩ := hh
  have hj' : (1:ℝ) < j := by
    apply lt_of_mul_lt_mul_right _ E.base.2.2.1.le
    linarith only [ht,hj]
  have hj₀ : (1:ℤ) < j := by exact_mod_cast hj'
  have hj₂ : (2:ℝ) ≤ j := by exact_mod_cast (show (2:ℤ) ≤ j by omega)
  exact ⟨he,by linarith only [hj,mul_le_mul_of_nonneg_right hj₂ E.base.2.2.1.le]⟩


end Soliton
end AncientKRF
end
