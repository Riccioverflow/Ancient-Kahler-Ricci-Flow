import KRFRank.SixAxis
import KRFRank.ThreeMatching

/-! # Transport a triple with controlled drops, including repeated weights -/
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

structure WeightDrop (t a b : ℝ) : Prop where
  pos : 0 < t
  gap : b+t ≤ a
  turn : Real.cos ((a-b)*(2*Real.pi/t)) = 1

omit [CompactSpace M] [ConnectedSpace M] [NeZero n] in
theorem WeightDrop.two (D : WeightDrop t a b) (hl : a-b < 3*t) :
    b = a-t ∨ b = a-2*t := by
  obtain ⟨k,hk,_⟩ := turn_of_positive D.pos (by linarith only [D.gap,D.pos]) D.turn
  rcases k with _|_|_|k
  · simp at hk
    linarith only [hk,D.pos,D.gap]
  · left
    push_cast at hk
    linarith only [hk]
  · right
    push_cast at hk
    linarith only [hk]
  push_cast at hk
  nlinarith only [hk,hl,D.pos,Nat.cast_nonneg (α := ℝ) k]

omit [ConnectedSpace M] [NeZero n] in
theorem SixAxis.drop (E : SixAxis H P Q σ) (ht : 0 < t)
    (hi : σ*t*b < σ*t*a) (hu : Real.cos ((b-a)*(2*Real.pi/|σ*t|)) = 1) :
    WeightDrop t (σ*a) (σ*b) := by
  have hv : σ*b < σ*a := by
    rw [mul_comm σ t,mul_assoc,mul_assoc] at hi
    exact lt_of_mul_lt_mul_left hi ht.le
  rw [E.mag,abs_of_pos ht] at hu
  have he : Real.cos ((σ*a-σ*b)*(2*Real.pi/t)) = 1 := by
    rcases E.sign with e|e
    · rw [e,one_mul,one_mul,← neg_sub b a,neg_mul,Real.cos_neg]
      exact hu
    simpa [e,sub_eq_add_neg,add_comm] using hu
  have hs := speed_bound ht (sub_pos.mpr hv).ne' he
  rw [abs_of_pos (sub_pos.mpr hv)] at hs
  exact ⟨ht,by linarith only [hs],he⟩

omit [CompactSpace M] [ConnectedSpace M] [NeZero n] in
theorem Triple.transport {R : ℝ → ℝ → Prop}
    {w : Fin Rk → ℝ}
    (hw : ThreeValues w a b c)
    (D : Triple G y k l s)
    (hm : ∀ (v : Module.Basis (Fin Rk) ℝ (Tw y)) (d : Fin Rk → ℝ),
      (∀ i j, G.inner y (v i) (v j) = if i = j then 1 else 0) →
      (∀ i, Weight G y (v i) (d i)) →
      ∃ ρ : Equiv.Perm (Fin Rk), ∀ i, R (w i) (d (ρ i))) :
    ∃ a' b' c', Triple G y a' b' c' ∧ R a a' ∧ R b b' ∧ R c c' := by
  obtain ⟨v,d,hv,hd,he⟩ := D
  obtain ⟨ρ,hρ⟩ := hm v d hv hd
  have hd' : ThreeValues (fun i => d (ρ i)) k l s := by
    intro F
    exact (Equiv.sum_comp ρ (fun i => F (d i))).trans (he F)
  have D : Triple G y k l s := ⟨v,d,hv,hd,he⟩
  rcases hw.match_three hd' (R := R) hρ with hr|hr|hr|hr|hr|hr
  · exact ⟨_,_,_,D,hr⟩
  · exact ⟨_,_,_,D.flip,hr⟩
  · exact ⟨_,_,_,D.swap,hr⟩
  · exact ⟨_,_,_,D.swap.flip,hr⟩
  · exact ⟨_,_,_,D.flip.swap,hr⟩
  · exact ⟨_,_,_,D.flip.swap.flip,hr⟩

omit [ConnectedSpace M] [NeZero n] in
theorem SixAxis.transport (E : SixAxis H P Q σ) (ht : 0 < t)
    {w : Fin Rk → ℝ} (hw : ThreeValues w (σ*a) (σ*b) (σ*c))
    (hm : ∀ (v : Module.Basis (Fin Rk) ℝ (Tw y)) (d : Fin Rk → ℝ),
      (∀ i j, G.inner y (v i) (v j) = if i = j then 1 else 0) →
      (∀ i, Weight G y (v i) (d i)) →
      ∃ ρ : Equiv.Perm (Fin Rk), ∀ i, σ*t*d (ρ i) < σ*t*w i ∧
        Real.cos ((d (ρ i)-w i)*(2*Real.pi/|σ*t|)) = 1) :
    ∃ a' b' c', Triple G y (σ*a') (σ*b') (σ*c') ∧
      WeightDrop t a a' ∧ WeightDrop t b b' ∧ WeightDrop t c c' := by
  obtain ⟨_,_,_,D⟩ := h.triple E.dim y
  obtain ⟨u,v,z,D',h₁,h₂,h₃⟩ := D.transport (R := fun i j => σ*t*j < σ*t*i ∧
    Real.cos ((j-i)*(2*Real.pi/|σ*t|)) = 1) hw hm
  refine ⟨σ*u,σ*v,σ*z,by rwa [E.twice,E.twice,E.twice],?_,?_,?_⟩
  · simpa only [E.twice] using E.drop ht h₁.1 h₁.2
  · simpa only [E.twice] using E.drop ht h₂.1 h₂.2
  simpa only [E.twice] using E.drop ht h₃.1 h₃.2


end Soliton
end AncientKRF
end
