import KRFRank.OppositeFrames

/-! # Rank comparison for the fixed tangent spaces -/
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

theorem return_rank (hk : IsKahler G J) (hs : gradientRicciSoliton G f 1)
    (hp : action hk f t p = p) (hx : x ∈ fixedComponent (action hk f t) p) :
    Module.finrank ℝ (returnSpace (action hk f t) p) ≤
      Module.finrank ℝ (returnSpace (action hk f t) x) := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let W := returnSpace (action hk f t) p
  obtain ⟨d,hd⟩ := orthogonal_family G W.subtype Subtype.val_injective
  have ht : RotatingFrame G J (action hk f t) p (fun _ : Fin (Module.finrank ℝ W) => 0) :=
    ⟨fun i => (d i).val,hd,fun i => turns_zero.mpr (d i).property⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  obtain ⟨u,hu,hr⟩ := ht.component hc hk (action_isometry hk hs t) hp hx
  have hi : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c he i
    have hh := congrArg (G.inner x (u i)) he
    simpa [map_sum,map_smul,smul_eq_mul,hu] using hh
  have hn := finrank_span_eq_card hi
  rw [Fintype.card_fin] at hn
  rw [← hn]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (turns_zero (J := J)).mp (hr i)

end Soliton
end AncientKRF
end
