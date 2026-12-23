import KRFRank.ReturnDescent

/-! # A uniform bound for opposite speeds inside a fixed component -/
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

theorem ReturnSign.speed_ceiling (hs : ReturnSign G x (2*Real.pi/t) σ) (h : StrictShrinker G J f)
    (ht : 0 < t) (hx : gradFun G f x = 0) (hq : gradFun G f q = 0)
    (hm : q ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) x)
    (hl : σ*f x < σ*f q)
    (hb : ∀ w b, w ≠ 0 → Weight G x w b → 0 < σ*b → |b| ≤ r)
    {w : Tw q} (hw : w ≠ 0) (ha : Weight G q w a)
    (ha' : σ*a < 0) (hc : Real.cos (a*(2*Real.pi/t)) = 1) : |a| ≤ r := by
  obtain ⟨s,y,h₁,hy,h₂,h₃,h₄⟩ := h.return_descent hq ht hw ha ha' hc
  have hx' : x ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) y := by
    unfold fixedComponent
    rw [← connectedComponentIn_eq h₃,← connectedComponentIn_eq hm]
    exact fixed_mem (action_fixed h.kahler hx _)
  have hy' := hs.joint_minimum h (left_ne_zero_of_mul ha'.ne) hx
    (fixed_flip (action_fixed h.kahler hy _) hx') (h₄.bound h (left_ne_zero_of_mul ha'.ne) hy hx')
    (2*Real.pi/|s|)
  have hq' : q ∈ fixedComponent (action h.kahler f (2*Real.pi/|s|)) x := by
    unfold fixedComponent
    rw [connectedComponentIn_eq hy']
    exact fixed_flip (action_fixed h.kahler hq _) h₂
  have hpos := lt_of_lt_of_le (abs_pos.mpr (right_ne_zero_of_mul ha'.ne)) h₁
  obtain ⟨v,b,_,hv,hv',hpos',hle,_⟩ := h.fixed_step hpos hx hq' hl
  exact h₁.trans (hle.trans (hb v b (unit_nonzero hv) hv' hpos'))


end Soliton
end AncientKRF
end
