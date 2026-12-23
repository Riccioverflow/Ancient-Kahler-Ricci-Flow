import KRFRank.LargePhase

/-! # Constraining slow endpoint speeds by a codimension one fixed component -/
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

theorem StrictShrinker.side_cap (h : StrictShrinker G J f)
    (hx : gradFun G f x = 0) (hy : gradFun G f y = 0)
    (ha : a ≠ 0) (hr : r ≠ 0) (hσ : σ ≠ 0)
    (hm : y ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) x)
    (hp : p ∈ fixedComponent (action h.kahler f (2*Real.pi/|r|)) y)
    (hl : σ*f p < σ*f x)
    (hs : ReturnSign G x (2*Real.pi/|a|) σ)
    (hd : Module.finrank ℝ (weightSpace G x b) = 2)
    (hw : ∀ w c, w ≠ 0 → Weight G x w c → c = a ∨ c = b ∨ c = 0)
    (he : Module.finrank ℝ (weightSpace G y r) = 2) :
    ∀ w c, G.inner y w w = 1 → Weight G y w c → c ≠ r → σ*c < 0 →
      Real.cos (c*(2*Real.pi/|a|)) = 1 ∧ (n+2:ℝ)*(-(σ*c)) ≤ σ*(f y-f x) := by
  have ht : Real.cos (r*(2*Real.pi/|a|)) ≠ 1 := by
    intro ht
    apply hl.not_ge
    apply hs.bound h hσ hx
    unfold fixedComponent
    rw [connectedComponentIn_eq hm]
    exact h.fixed_lift hy (abs_pos.mpr ha) hr ht hp
  have hb (w c) (h₁ : w ≠ 0) (h₂ : Weight G x w c) (h₃ : Real.cos (c*(2*Real.pi/|a|)) ≠ 1) :
      c = b := by
    rcases hw w c h₁ h₂ with hh|hh|hh
    · rw [hh] at h₃
      exact (h₃ (angle_at_period (abs_pos.mpr ha) (.inr rfl)).1).elim
    · exact hh
    exact (h₃ (by rw [hh,zero_mul,Real.cos_zero])).elim
  intro w c hu hv hn hc
  have ht' := h.only_nonreturn hx hy hm hd hb he ht w c (unit_nonzero hu) hv hn
  have hn' := right_ne_zero_of_mul hc.ne
  obtain ⟨z,k,hz,_,hk,hg⟩ := h.sharp_step hy hu hv hn'
  have hxz : z ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) x := by
    unfold fixedComponent
    rw [connectedComponentIn_eq hm]
    exact h.fixed_lift hy (abs_pos.mpr ha) hn' ht' hz
  have hk' : (n+2:ℝ) ≤ 2*k := by exact_mod_cast hk
  exact ⟨ht',by linarith only [hs.bound h hσ hx hxz,
    mul_le_mul_of_nonpos_right hk' hc.le,congrArg (fun u : ℝ => σ*u) hg]⟩


end Soliton
end AncientKRF
end
