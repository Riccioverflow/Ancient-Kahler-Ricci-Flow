import KRFRank.HalfSpeed

/-! # Sharp displacement fixes the third weight when two speeds are complementary -/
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
variable {D : SixSpectrum H P Q σ a b c d}

theorem SixAxis.sharp (E : SixAxis H P Q σ) (hx : gradFun G f x = 0)
    (hr : 0 < Module.finrank ℝ (weightSpace G x (σ*s))) :
    σ*(3-f Q) + 8*s ≤ σ*(3-f x) ∧ σ*(3-f x) ≤ σ*(3-f P) + 8*s := by
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank hr
  obtain ⟨hl,hu⟩ := H.sharp_bounds hx hv hw
  have hn : (n:ℝ) = 6 := by exact_mod_cast E.dim
  rcases E.order with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> rw [hn] at hl hu <;>
    constructor <;> linarith only [hl,hu]

omit [NeZero n] [ConnectedSpace M] in
theorem SixSpectrum.low_value (D : SixSpectrum H P Q σ a b c d) :
    σ*(3-f P) = 2*(b+a+r) := by
  rw [D.first.value h D.axis.dim D.axis.lower]
  rcases D.axis.sign with e|e <;> rw [e] <;> ring

omit [NeZero n] [ConnectedSpace M] in
theorem SixSpectrum.high_value (D : SixSpectrum H P Q σ a b c d) :
    σ*(3-f Q) = -2*(d+c+r) := by
  rw [D.last.value h D.axis.dim D.axis.upper]
  rcases D.axis.sign with e|e <;> rw [e] <;> ring

theorem SixSpectrum.pin (D : SixSpectrum H P Q σ a b c d)
    (hx : gradFun G f x = 0) (hp : x ≠ P) (hq : x ≠ Q)
    (hb : 0 < Module.finrank ℝ (weightSpace G x (σ*(-b))))
    (hc : 0 < Module.finrank ℝ (weightSpace G x (σ*c))) : MiddleTriple D x := by
  have he : σ*(-b) ≠ σ*c := fun e => by
    linarith only [mul_left_cancel₀ D.axis.nonzero e,D.bounds.1,D.right]
  obtain ⟨s,U⟩ := h.pair_triple D.axis.dim hb hc he
  have hv : σ*(3-f x) = 2*(-b+c+σ*s) := by
    rw [U.value h D.axis.dim hx]
    rcases D.axis.sign with e|e <;> rw [e] <;> ring
  have hl := (D.axis.sharp hx hb).2
  have hu := (D.axis.sharp hx hc).1
  have hs : σ*s = a-b := by
    rw [D.low_value,hv] at hl
    rw [D.high_value,hv] at hu
    linarith only [hl,hu,D.outer,D.inner]
  refine ⟨hx,hp,hq,?_⟩
  rw [← hs,D.axis.twice]
  exact U.flip

variable [SigmaCompactSpace M]

theorem MiddleTriple.half_excluded (X : MiddleTriple D x) (he : a = d)
    (hy : gradFun G f y = 0) (hp : y ≠ P) (hq : y ≠ Q)
    (Y : SymmetricSaddle G y t) : t < a := by
  have ht : t ≤ a := by linarith only [D.axis.symmetric_bound hy hp hq Y,he,D.outer]
  refine ht.lt_of_ne ?_
  intro e
  subst t
  have h₁ := Y.plus
  have h₂ := Y.minus
  apply X.no_both (y := y)
  apply D.reverse.pin hy hq hp
  · rw [← he]
    rcases D.axis.sign with e|e
    · rw [e,neg_one_mul,neg_neg]
      exact (by decide : 0 < 2).trans_le h₁
    rw [e,neg_neg,one_mul]
    exact (by decide : 0 < 2).trans_le h₂
  rcases D.axis.sign with e|e
  · rw [e,neg_one_mul]
    exact (by decide : 0 < 2).trans_le h₂
  rw [e,neg_neg,one_mul]
  exact (by decide : 0 < 2).trans_le h₁


end Soliton
end AncientKRF
end
