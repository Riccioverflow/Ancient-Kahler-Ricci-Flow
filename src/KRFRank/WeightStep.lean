import KRFRank.ReturnTrace

/-! # A critical level at an integral step along every nonzero weight -/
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

theorem StrictShrinker.weight_step (h : StrictShrinker G J f) (hx : gradFun G f x = 0)
    (hv : G.inner x v v = 1) (hw : Weight G x v a) (ha : a ≠ 0) :
    ∃ (y : M) (k : ℕ), y ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) x ∧
      gradFun G f y = 0 ∧ 0 < k ∧ f y - f x = 2*k*a := by
  obtain ⟨y,w,c,hy,hy',hl,_⟩ := hw.follow_phase h.kahler h.soliton h.positive hx hv hv hw
    (σ := a) (mul_self_pos.mpr ha)
  have hr := abs_pos.mpr ha
  rcases ha.lt_or_gt with hn|hn
  · have hxy : f y < f x := lt_of_not_ge fun he => hl.not_ge (mul_le_mul_of_nonpos_left he hn.le)
    have hc : x ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) y := by
      have he : fixedComponent (action h.kahler f (2*Real.pi/|a|)) x =
          fixedComponent (action h.kahler f (2*Real.pi/|a|)) y := connectedComponentIn_eq hy
      rw [← he]
      exact fixed_mem (action_fixed h.kahler hx _)
    obtain ⟨k,hk,he⟩ := h.return_order hr hy' hx hc hxy
    rw [abs_of_neg hn] at he
    exact ⟨y,k,hy,hy',hk,by linarith only [he]⟩
  obtain ⟨k,hk,he⟩ := h.return_order hr hx hy' hy (lt_of_mul_lt_mul_left hl hn.le)
  rw [abs_of_pos hn] at he
  exact ⟨y,k,hy,hy',hk,he⟩

end Soliton
end AncientKRF
end
