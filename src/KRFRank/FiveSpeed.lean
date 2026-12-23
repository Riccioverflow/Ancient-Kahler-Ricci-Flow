import KRFRank.TailCap

/-! # Integer speeds and the unique remaining endpoint triple -/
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

omit [SigmaCompactSpace M] in
theorem SixEnds.count_speed (E : SixEnds H P Q x σ t L B)
    (hs : 0 < s) (hh : 0 < Module.finrank ℝ (weightSpace G P (σ*s))) :
    ∃ k : ℕ, s = k*t := by
  have h₀ := E.period.turn E.lower hh
  have he : Real.cos (s*(2*Real.pi/t)) = 1 := by
    rcases E.sign with h|h <;> simpa only [h,one_mul,neg_one_mul,neg_mul,Real.cos_neg] using h₀
  obtain ⟨k,hk,_⟩ := turn_of_positive E.base.1 hs he
  exact ⟨k,hk⟩

theorem SecondSaddle.five (Y : SecondSaddle E y U) (Z : SecondSaddle E.reverse z V)
    (hne : U ≠ r-B) : L = t ∧ B = 2*t ∧ r = 5*t := by
  obtain ⟨_,hr⟩ := Y.large_gap hne
  have hh := Y.estimate Z hne
  have ht := E.base.1
  have hB := small_contribution ht E.low E.order hr hh
  obtain ⟨i,hi⟩ := E.count_speed E.base.2.2.1 E.first.right
  have hb : B = 2*t := by
    have hl : (1:ℝ) < i := lt_of_mul_lt_mul_right (by rw [one_mul,← hi]; exact E.large) ht.le
    have hu : (i:ℝ) < 3 := lt_of_mul_lt_mul_right (by rw [← hi]; exact hB) ht.le
    have hlo : 1 < i := by exact_mod_cast hl
    have hup : i < 3 := by exact_mod_cast hu
    rw [hi,show i = 2 by omega,Nat.cast_ofNat]
  obtain ⟨j,hj⟩ := E.count_speed E.base.2.1 E.first.swap.first
  have hl : L = t := by
    have hlo : (1:ℝ) ≤ j := le_of_mul_le_mul_right (by rw [one_mul,← hj]; exact E.low) ht
    have hup : (j:ℝ) < 2 := lt_of_mul_lt_mul_right (by rw [← hj,← hb]; exact E.order) ht.le
    have h₀ : 1 ≤ j := by exact_mod_cast hlo
    have h₁ : j < 2 := by exact_mod_cast hup
    rw [hj,show j = 1 by omega,Nat.cast_one,one_mul]
  rw [hb,hl] at hh
  have h₀ : 5*t ≤ r := by linarith only [hb,hr]
  have h₁ := exact_contribution ht h₀ hh
  obtain ⟨k,hk⟩ := E.count_speed H.pos E.first.first
  have h₃ : (5:ℝ) ≤ k := le_of_mul_le_mul_right (by rw [← hk]; exact h₀) ht
  have h₄ : (k:ℝ) < 6 := lt_of_mul_lt_mul_right (by rw [← hk]; exact h₁) ht.le
  have h₅ : 5 ≤ k := by exact_mod_cast h₃
  have h₆ : k < 6 := by exact_mod_cast h₄
  exact ⟨hl,hb,by rw [hk,show k = 5 by omega,Nat.cast_ofNat]⟩


end Soliton
end AncientKRF
end
