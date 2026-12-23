import KRFRank.LeastPeriod

/-! # Restrictions on the speeds of a rank four Hessian at a critical point -/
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

omit [ConnectedSpace M] [CompactSpace M] [NeZero n] in
theorem CriticalPeriod.twice_le (ht : CriticalPeriod G f t)
    (hx : gradFun G f x = 0) (ha : 0 < Module.finrank ℝ (weightSpace G x a))
    (hb : 0 < Module.finrank ℝ (weightSpace G x b))
    (hne : a ≠ 0) (hu : Real.cos (b*(2*Real.pi/|a|)) ≠ 1) : 2*t ≤ |a| := by
  by_contra! hl
  have he := (small_turn ht.1 hl (ht.turn hx ha)).resolve_left hne
  apply hu
  rw [he]
  exact ht.turn hx hb

theorem RankFourPoint.separated_gaps (S : RankFourPoint H x a b) (hn : 6 ≤ n)
    (hl : Real.cos (a*(2*Real.pi/|b|)) ≠ 1)
    (hu : Real.cos (b*(2*Real.pi/|a|)) ≠ 1)
    (ht : CriticalPeriod G f t) : 4*t < r ∧ t ≤ |a+b| := by
  have ha : 0 < Module.finrank ℝ (weightSpace G x a) := by rw [S.plus]; decide
  have hb : 0 < Module.finrank ℝ (weightSpace G x b) := by rw [S.minus]; decide
  have hne : a + b ≠ 0 := by
    intro e
    apply hl
    exact (angle_at_period (abs_pos.mpr S.neg.ne)
      (.inr (by rw [abs_of_pos S.pos,abs_of_neg S.neg]; linarith only [e] : |a| = |b|))).1
  constructor
  · have h₁ := ht.twice_le S.critical ha hb S.pos.ne' hu
    have h₂ := ht.twice_le S.critical hb ha S.neg.ne hl
    rw [abs_of_pos S.pos] at h₁
    rw [abs_of_neg S.neg] at h₂
    have hw := (S.separate hn hl hu).1
    by_contra! hle
    apply hne
    linarith only [h₁,h₂,hw,hle]
  refine speed_bound ht.1 hne ?_
  have h₁ := ht.turn S.critical ha
  have h₂ := ht.turn S.critical hb
  have hs := Real.sin_sq_add_cos_sq (a*(2*Real.pi/t))
  rw [h₁] at hs
  have hz : Real.sin (a*(2*Real.pi/t)) = 0 := by nlinarith only [hs]
  rw [add_mul,Real.cos_add,h₁,h₂,hz,zero_mul,sub_zero,one_mul]


end Soliton
end AncientKRF
end
