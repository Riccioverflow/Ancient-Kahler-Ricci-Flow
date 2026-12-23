import KRFRank.MassNullity

/-! # Identical levels when a one-sided fixed component meets another saddle -/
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


variable {y : M}

omit [NeZero n] [ConnectedSpace M] in
theorem StrictShrinker.fixed_lift (h : StrictShrinker G J f)
    (hy : gradFun G f y = 0) (ha : 0 < a) (hb : b ≠ 0)
    (ht : Real.cos (b*(2*Real.pi/a)) = 1)
    (hp : p ∈ fixedComponent (action h.kahler f (2*Real.pi/|b|)) y) :
    p ∈ fixedComponent (action h.kahler f (2*Real.pi/a)) y := by
  have h₁ : Real.cos (|b| *(2*Real.pi/a)) = 1 := by
    rcases hb.lt_or_gt with hl|hl
    · rwa [abs_of_neg hl,neg_mul,Real.cos_neg]
    rwa [abs_of_pos hl]
  obtain ⟨k,_,he⟩ := turn_of_positive ha (abs_pos.mpr hb) h₁
  rw [he]
  exact fixed_multiple (action_fixed h.kahler hy _) hp k

theorem StrictShrinker.large_return (h : StrictShrinker G J f)
    (hx : gradFun G f x = 0) (hy : gradFun G f y = 0)
    (ha : a ≠ 0)
    (hd : n ≤ Module.finrank ℝ (weightSpace G x a) + Module.finrank ℝ (weightSpace G x 0) +
      Module.finrank ℝ (weightSpace G y 0))
    (hs : ReturnSign G x (2*Real.pi/|a|) σ)
    (hl : σ*f p < σ*f x)
    (he : ∀ w c, w ≠ 0 → Weight G y w c → σ*c < 0 →
      p ∈ fixedComponent (action h.kahler f (2*Real.pi/|c|)) y) :
    f y = f x := by
  have hn : σ ≠ 0 := by intro hz; rw [hz,zero_mul,zero_mul] at hl; exact lt_irrefl _ hl
  have hm : y ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) x := by
    by_contra h₀
    exact hd.not_gt (h.fixed_bound hx hy ha (angle_at_period (abs_pos.mpr ha) (.inr rfl)).1 h₀)
  have hu := hs.bound h hn hx hm
  have hk : ReturnSign G y (2*Real.pi/|a|) σ := by
    intro w c hw hc ht
    by_contra! h₁
    have hp := h.fixed_lift hy (abs_pos.mpr ha) (right_ne_zero_of_mul h₁.ne) ht (he w c hw hc h₁)
    apply hl.not_ge
    apply hs.bound h hn hx
    unfold fixedComponent
    rwa [connectedComponentIn_eq hm]
  have hv := hk.bound h hn hy (q := x) (by
    unfold fixedComponent
    rw [← connectedComponentIn_eq hm]
    exact fixed_mem (action_fixed h.kahler hx _))
  exact mul_left_cancel₀ hn (le_antisymm hv hu)


end Soliton
end AncientKRF
end
