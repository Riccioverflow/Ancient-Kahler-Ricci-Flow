import KRFRank.WeightProduct

/-! # A zero-dimensional extreme level consists of one point -/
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


theorem StrictShrinker.finite_nondegenerate (h : StrictShrinker G J f) :
    {y | gradFun G f y = 0 ∧ Module.finrank ℝ (weightSpace G y 0) = 0}.Finite := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  refine (isolated_finite hc h.kahler h.soliton).subset ?_
  intro y hy
  exact ⟨hy.1,(isolated_iff_kernel hc h.kahler h.soliton hy.1).mpr
    (weight_zero_of_rank hy.2)⟩

theorem FastSlice.isolated_extreme (H : FastSlice h p q r) {y : M}
    (hx : (∀ z, f x ≤ f z) ∨ (∀ z, f z ≤ f x))
    (hz : Module.finrank ℝ (weightSpace G x 0) = 0) (hy : f y = f x) : y = x := by
  by_contra hn
  have hi := (h.extreme_connected hx).infinite_of_nontrivial ⟨y,hy,x,rfl,hn⟩
  exact hi (h.finite_nondegenerate.subset (fun _ hu =>
    ⟨extreme_critical G hx hu,(H.extreme_rank hx hu 0).trans hz⟩))


end Soliton
end AncientKRF
end
