import KRFRank.ThirdSaddle

/-! # The extra contribution exceeds the opposite endpoint allowance -/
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
theorem SecondSaddle.other_lower (E : SixEnds H P Q x σ t L B) (Z : SecondSaddle E.reverse z V)
    (hl : L = t) (hb : B = 2*t) (hr : r = 5*t) (hv : V = L) :
    f z ≠ 3 ∧ tailTerm (-σ) (f z) (coeff G z 3) = 16/t := by
  have ht := E.saddle.pos
  have hi : -σ*(f z-3) = 8*t := by rw [Z.value,hv,hr,hb,hl]; ring
  have hd : coeff G z 3 = -σ*(4*t^3) := by rw [Z.product,hv,hr,hb,hl]; ring
  constructor
  · intro e
    rw [e,sub_self,mul_zero] at hi
    linarith only [ht,hi]
  rw [tailTerm,hi,max_eq_left (by positivity : 0 ≤ 8*t),hd,mul_div_mul_left _ _ (neg_ne_zero.mpr E.nonzero)]
  field_simp
  ring

omit [ConnectedSpace M] [NeZero n] [SigmaCompactSpace M] in
theorem ThirdSaddle.tail (W : ThirdSaddle E w d) :
    f w ≠ 3 ∧ 32/(3*t) ≤ tailTerm (-σ) (f w) (coeff G w 3) := by
  have ht := E.saddle.pos
  have hd := W.pos
  have hi : -σ*(f w-3) = 2*(2*t+d) := by
    rw [W.triple.value h E.dim W.critical]
    rcases E.sign with e|e <;> rw [e] <;> ring
  have h₀ : coeff G w 3 = -σ*(3*t^2*d) := by
    rw [W.triple.product]
    rcases E.sign with e|e <;> rw [e] <;> ring
  constructor
  · intro e
    rw [e,sub_self,mul_zero] at hi
    linarith only [ht,hd,hi]
  rw [tailTerm,hi,max_eq_left (by positivity : 0 ≤ 2*(2*t+d)),h₀,
    mul_div_mul_left _ _ (neg_ne_zero.mpr E.nonzero)]
  field_simp
  linarith only [sq_nonneg (d-2*t)]

theorem SecondSaddle.complement (Y : SecondSaddle E y U) (Z : SecondSaddle E.reverse z V) :
    U = r-B := by
  classical
  by_contra hne
  obtain ⟨hl,hb,hr⟩ := Y.five Z hne
  have hv := Y.other Z hne
  obtain ⟨w,d,_,hwz,W⟩ := Y.third Z hne
  obtain ⟨hz,hz'⟩ := SecondSaddle.other_lower E Z hl hb hr hv
  obtain ⟨hw,hw'⟩ := W.tail
  have hwp : w ≠ P := fun e => W.above.ne (by rw [e])
  let S : Finset M := {z,w}
  have hs : ∀ x ∈ S, gradFun G f x = 0 ∧ f x ≠ 3 ∧ x ≠ P := by
    intro u hu
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact ⟨Z.critical,hz,Z.distinct.2⟩
    exact ⟨W.critical,hw,hwp⟩
  have h₀ := E.reverse.tail_cap S hs
  have hh : ∀ u, gradFun G f u = 0 → u ≠ P → u ∉ S →
      0 ≤ tailTerm (-σ) (f u) (coeff G u 3) := by
    intro u hu hup h₁
    by_cases hq : u = Q
    · rw [hq,E.reverse.head_zero]
    simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at h₁
    have ha := Z.away W.critical (by simpa using W.below) W.from_upper hu hq h₁.1 h₁.2
    exact E.reverse.tail_sign hu hq hup
      (E.reverse.core_lower hu (E.reverse.left_strict hq) (E.reverse.right_strict hup) ha).1
  have hi := h₀ hh
  have ht := E.saddle.pos
  have hc : 4*((r+(r-(r-L))+(r-(r-B)))^2 / (r*(r-(r-L))*(r-(r-B)))) = 128/(5*t) := by
    rw [show r-(r-L) = L by ring,show r-(r-B) = B by ring,hr,hb,hl]
    field_simp
    ring
  unfold S at hi
  rw [Finset.sum_insert (by simpa using hwz.symm : z ∉ ({w} : Finset M)),Finset.sum_singleton,hz',hc] at hi
  have ht' : 128/(5*t) < 16/t + 32/(3*t) := by
    field_simp
    norm_num
  linarith only [ht',hw',hi]


end Soliton
end AncientKRF
end
