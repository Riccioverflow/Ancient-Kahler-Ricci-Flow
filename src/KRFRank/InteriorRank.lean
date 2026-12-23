import KRFRank.FixedDimension
import KRFRank.WeightFrames

/-! # A bound on the nullity at every interior level from disjoint fixed components -/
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

theorem StrictShrinker.fixed_bound (h : StrictShrinker G J f)
    (hp : gradFun G f p = 0) (hx : gradFun G f x = 0)
    (ha : a ≠ 0) (ht : Real.cos (a*t) = 1)
    (hdis : x ∉ fixedComponent (action h.kahler f t) p) :
    Module.finrank ℝ (weightSpace G p a) + Module.finrank ℝ (weightSpace G p 0) +
      Module.finrank ℝ (weightSpace G x 0) < n := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let A := action h.kahler f t
  have hd : Disjoint (fixedComponent A p) (fixedComponent A x) := by
    apply Set.disjoint_left.mpr
    intro w hw hw'
    apply hdis
    change x ∈ fixedComponent A p
    unfold fixedComponent
    rw [connectedComponentIn_eq hw,← connectedComponentIn_eq hw']
    exact fixed_mem (action_fixed h.kahler hx _)
  have hi := action_isometry h.kahler h.soliton t
  have hl := fixed_dimension h.kahler h.positive hi hi (action_fixed h.kahler hp _)
    (action_fixed h.kahler hx _) (h.pair_frame hp ha ht) (h.zero_frame hx t) hd
  rwa [finrank_euclideanSpace_fin] at hl

theorem FastSlice.interior_rank (H : FastSlice h p q r) (hx : gradFun G f x = 0)
    (hp : f p < f x) (hq : f x < f q) :
    Module.finrank ℝ (weightSpace G p r) + Module.finrank ℝ (weightSpace G p 0) +
      Module.finrank ℝ (weightSpace G x 0) < n := by
  refine h.fixed_bound H.lower hx H.pos.ne' (angle_at_period H.pos (.inr (abs_of_pos H.pos))).1 ?_
  intro hh
  exact (H.levels x hh hx).elim hp.ne' hq.ne



end Soliton
end AncientKRF
end
