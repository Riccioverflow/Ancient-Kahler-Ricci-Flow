import KRFRank.SignedExtreme

/-! # Dimension bound for three distinct weight spaces -/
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


open Finset

omit [CompactSpace M] [NeZero n] in
theorem three_ranks (h : StrictShrinker G J f) (x : M) (ha : 0 < a) (hb : b < 0) :
    Module.finrank ℝ (weightSpace G x a) + Module.finrank ℝ (weightSpace G x b) +
      Module.finrank ℝ (weightSpace G x 0) ≤ n := by
  obtain ⟨e,c,he,hc⟩ := weight_basis h.kahler h.positive x
  let S := fun r => univ.filter (fun i => c i = r)
  have hs {r t} (hne : r ≠ t) : Disjoint (S r) (S t) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact hne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hi').2)
  have hd : Disjoint (S a ∪ S b) (S 0) :=
    Finset.disjoint_union_left.mpr ⟨hs ha.ne',hs hb.ne⟩
  have hcard := card_le_univ (S a ∪ S b ∪ S 0)
  rw [card_union_of_disjoint hd,card_union_of_disjoint (hs (hb.trans ha).ne'),
    Fintype.card_fin] at hcard
  unfold S at hcard
  rw [weight_count he hc,weight_count he hc,weight_count he hc,finrank_euclideanSpace_fin] at hcard
  exact hcard


end Soliton
end AncientKRF
end
