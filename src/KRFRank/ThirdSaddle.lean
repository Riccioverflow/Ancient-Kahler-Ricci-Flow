import KRFRank.FiveMissing

/-! # A third saddle forced by the speed three in the exceptional triple -/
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

structure ThirdSaddle (_E : SixEnds H P Q x σ t L B) (w : M) (d : ℝ) : Prop where
  critical : gradFun G f w = 0
  above : σ*f P < σ*f w
  below : σ*f w < σ*f Q
  from_upper : w ∈ fixedComponent (action h.kahler f (2*Real.pi/(r-B))) Q
  pos : 0 < d
  triple : Triple G w (-(σ*t)) (σ*(3*t)) (σ*d)

theorem SecondSaddle.third (Y : SecondSaddle E y U) (Z : SecondSaddle E.reverse z V)
    (hne : U ≠ r-B) :
    ∃ w d, w ≠ y ∧ w ≠ z ∧ ThirdSaddle E w d := by
  obtain ⟨hl,hb,hr⟩ := Y.five Z hne
  have hu := (Y.large_gap hne).1
  have hv := Y.other Z hne
  have ht := E.saddle.pos
  have hc : r-B = 3*t := by linarith only [hr,hb]
  have hh : t < r-B := by linarith only [hc,ht]
  obtain ⟨w,c,hw,hq,hm,h₀,h₁,h₂,_,he⟩ :=
    E.reverse.trade hh E.reverse.first.swap.first E.reverse.first.first
  rw [neg_mul,neg_neg,hc] at h₁
  have h₃ : 0 < Module.finrank ℝ (weightSpace G w (σ*(3*t))) := by rw [h₁]; decide
  obtain ⟨hwp,hwy,hwz⟩ := Y.five_missing Z hl hb hr hu hv h₃
  have hp := E.left_strict hwp
  have hqw : σ*f w < σ*f Q := by simpa using hq
  have hz := Z.from_upper
  rw [hv] at hz
  have ha := Y.away Z.critical (by simpa using Z.below) hz hw hwp hwy hwz
  obtain ⟨h₄,h₅⟩ := E.core_lower hw hp hqw ha
  obtain ⟨v,hv',hw'⟩ := unit_of_weight_rank h₂
  have h₆ := h₅ v _ (unit_nonzero hv') hw'
  rw [neg_mul,mul_neg,E.twice] at h₆
  have hc' : -σ*c ≠ 0 := fun e => unit_nonzero hv' (weight_zero_of_rank h₀ v (by rwa [e] at hw'))
  have h₇ := E.period.bound hw h₂ hc'
  rw [abs_mul,abs_neg,E.abs_sign,one_mul] at h₇
  rw [hc,hr] at he
  obtain ⟨h₈,h₉⟩ := five_shift ht (by linarith only [h₆] : c ≤ t) h₇ he
  refine ⟨w,-c,hwy,hwz,hw,hp,hqw,hm,neg_pos.mpr h₈,?_⟩
  obtain ⟨_,_,_,A⟩ := h.triple E.dim w
  obtain ⟨_,_,A⟩ := A.relabel h₄
  rw [neg_mul,← mul_neg] at h₂
  refine A.two_more h₃ h₂ ?_ ?_ (fun e => h₉ (mul_left_cancel₀ E.nonzero e.symm))
  · rw [← mul_neg]
    intro e
    linarith only [mul_left_cancel₀ E.nonzero e,ht]
  rw [← mul_neg]
  intro e
  linarith only [mul_left_cancel₀ E.nonzero e,ht,h₈]


end Soliton
end AncientKRF
end
