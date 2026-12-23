import KRFRank.CoreSquare

/-! # A fourth degree test eliminating regular saddles with speeds of least magnitude -/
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

def fourthCorrection (t z d : ℝ) := (z^4 - 4*t^2*z^2) / d

theorem FastSlice.strict_correction (H : FastSlice h p q r) (hn : n = 6) (t : ℝ) :
    ∃ S : Finset M, (∀ y, y ∈ S ↔ gradFun G f y = 0 ∧ f y ≠ 3) ∧
    ∑ y ∈ S, fourthCorrection t (3-f y) (coeff G y 3) < 0 := by
  obtain ⟨S,hS,h₀,_⟩ := H.center_sum hn
  refine ⟨S,hS,?_⟩
  unfold fourthCorrection
  simp_rw [sub_div,mul_div_assoc]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,h₀,mul_zero,sub_zero]
  exact H.fourth_six hn hS

omit [NeZero n] [ConnectedSpace M] [SigmaCompactSpace M] in
theorem SixEnds.signs (E : SixEnds H P Q x σ t L B) :
    σ*f P < σ*3 ∧ σ*3 < σ*f Q := by
  obtain ⟨ht,hl,hb,hr⟩ := E.base
  constructor
  · linarith only [E.first_value,hl,hb,hr]
  linarith only [E.last_value,hl,hb,hr,E.order]

omit [NeZero n] [ConnectedSpace M] [SigmaCompactSpace M] in
theorem SixEnds.ne (E : SixEnds H P Q x σ t L B) : P ≠ Q :=
  fun e => E.gap_pos.ne (by rw [e])

omit [NeZero n] [ConnectedSpace M] [SigmaCompactSpace M] in
theorem SixEnds.left_ne (E : SixEnds H P Q x σ t L B) : f P ≠ 3 :=
  fun e => E.signs.1.ne (by rw [e])

omit [NeZero n] [ConnectedSpace M] [SigmaCompactSpace M] in
theorem SixEnds.right_ne (E : SixEnds H P Q x σ t L B) : f Q ≠ 3 :=
  fun e => E.signs.2.ne (by rw [e])

omit [SigmaCompactSpace M] in
theorem SixEnds.left_strict (E : SixEnds H P Q x σ t L B) (hy : y ≠ P) : σ*f P < σ*f y := by
  have hp := E.base.2.1
  have hb := E.base.2.2.1
  have hr := H.pos
  have hz : Module.finrank ℝ (weightSpace G P 0) = 0 := by
    rw [E.first.count,ite_eq_right (mul_ne_zero E.nonzero hr.ne'),
      ite_eq_right (mul_ne_zero E.nonzero hp.ne'),ite_eq_right (mul_ne_zero E.nonzero hb.ne')]
  apply (E.range y).1.lt_of_ne
  intro e
  apply hy
  refine H.isolated_extreme ?_ hz (mul_left_cancel₀ E.nonzero e.symm)
  rcases E.sign with h|h
  · exact .inl fun z => by simpa only [h,one_mul] using (E.range z).1
  exact .inr fun z => by simpa only [h,neg_one_mul,neg_le_neg_iff] using (E.range z).1

omit [SigmaCompactSpace M] in
theorem SixEnds.right_strict (E : SixEnds H P Q x σ t L B) (hy : y ≠ Q) : σ*f y < σ*f Q := by
  simpa only [neg_mul,neg_lt_neg_iff] using E.reverse.left_strict hy


end Soliton
end AncientKRF
end
