import KRFRank.WeightStep
import KRFRank.AdjacentLevels

/-! # All weights toward the adjacent extreme level return to its whole critical set -/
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


variable [ConnectedSpace M]

theorem StrictShrinker.adjacent_order (h : StrictShrinker G J f)
    (hp : (∀ z, f p ≤ f z) ∨ (∀ z, f z ≤ f p))
    (hx : gradFun G f x = 0) (hm : ∀ z, gradFun G f z = 0 → σ*f z < σ*f x → f z = f p)
    (hv : G.inner x v v = 1) (hw : Weight G x v a) (ha : σ*a < 0) :
    p ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) x ∧
      ∃ k : ℕ, 0 < k ∧ f p - f x = 2*k*a := by
  have hne : a ≠ 0 := right_ne_zero_of_mul ha.ne
  obtain ⟨y,k,hy,hy',hk,he⟩ := h.weight_step hx hv hw hne
  have hl : σ*f y < σ*f x := by
    have hh : 2*(k:ℝ)*(σ*a) < 0 := mul_neg_of_pos_of_neg (by positivity) ha
    linear_combination hh + σ*he
  have hy₁ := hm y hy' hl
  let A := action h.kahler f (2*Real.pi/|a|)
  have h₁ : fixedComponent A x = fixedComponent A y := connectedComponentIn_eq hy
  have h₂ : fixedComponent A p = fixedComponent A y :=
    connectedComponentIn_eq (h.extreme_component hp hy₁ _)
  refine ⟨?_,k,hk,by rwa [← hy₁]⟩
  rw [h₁,← h₂]
  exact fixed_mem (action_fixed h.kahler (extreme_critical G hp rfl) _)

end Soliton
end AncientKRF
end
