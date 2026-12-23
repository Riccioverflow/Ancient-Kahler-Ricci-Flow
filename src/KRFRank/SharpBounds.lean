import KRFRank.SharpStep

/-! # Pointwise bounds on the shifted critical weights -/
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

theorem FastSlice.sharp_bounds (H : FastSlice h p q r)
    (hx : gradFun G f x = 0) (hv : G.inner x v v = 1) (hw : Weight G x v a) :
    f p ≤ f x + (n+2:ℝ)*a ∧ f x + (n+2:ℝ)*a ≤ f q := by
  rcases eq_or_ne a 0 with he|ha
  · rw [he,mul_zero,add_zero]; exact H.range x
  obtain ⟨y,k,_,_,hk,hy⟩ := h.sharp_step hx hv hw ha
  have hn : (n:ℝ)+2 ≤ 2*k := by exact_mod_cast hk
  rcases ha.lt_or_gt with hn'|hn'
  · have he := mul_le_mul_of_nonpos_right hn hn'.le
    have hl := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ n+2 by positivity) hn'.le
    constructor <;> linarith only [he,hy,(H.range y).1,(H.range x).2,hl]
  have he := mul_le_mul_of_nonneg_right hn hn'.le
  have hl := mul_nonneg (show (0:ℝ) ≤ n+2 by positivity) hn'.le
  constructor <;> linarith only [he,hy,(H.range y).2,(H.range x).1,hl]


end Soliton
end AncientKRF
end
