import KRFRank.TurnTotal
import KRFRank.ExtremeChoice

/-! # Critical value differences on a fixed component of a return -/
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

theorem StrictShrinker.return_trace (h : StrictShrinker G J f) (hr : 0 < r)
    (hp : gradFun G f p = 0) (hq : gradFun G f q = 0)
    (hc : q ∈ fixedComponent (action h.kahler f (2*Real.pi/r)) p) :
    ∃ k : ℤ, f q - f p = 2*k*r := by
  obtain ⟨d,a,hd,ha⟩ := weight_basis h.kahler h.positive p
  obtain ⟨e,b,he,hb⟩ := weight_basis h.kahler h.positive q
  obtain ⟨ρ,hρ⟩ := weight_matching h.soliton hp hq hc hd ha he hb
  obtain ⟨k,hk⟩ := turn_total hr (paired_spectrum h.kahler hd ha)
    (paired_spectrum h.kahler he hb) ρ hρ
  refine ⟨k,?_⟩
  rw [← critical_scalar h.normalized hq,← critical_scalar h.normalized hp,weight_trace he hb,
    weight_trace hd ha,← hk]
  ring

theorem StrictShrinker.return_order (h : StrictShrinker G J f) (hr : 0 < r)
    (hp : gradFun G f p = 0) (hq : gradFun G f q = 0)
    (hc : q ∈ fixedComponent (action h.kahler f (2*Real.pi/r)) p) (hl : f p < f q) :
    ∃ k : ℕ, 0 < k ∧ f q - f p = 2*k*r :=
  nat_of_positive_turn hr hl (h.return_trace hr hp hq hc)

end Soliton
end AncientKRF
end
