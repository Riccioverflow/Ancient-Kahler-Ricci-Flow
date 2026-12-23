import KRFRank.ExtremeChoice

/-! # Critical levels immediately adjacent to each endpoint -/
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

theorem FastSlice.adjacent (H : FastSlice h p q r) :
    ∃ x y, gradFun G f x = 0 ∧ gradFun G f y = 0 ∧
      f p < f x ∧ f x ≤ f y ∧ f y < f q ∧
      ∀ z, gradFun G f z = 0 → f z = f p ∨ f z = f q ∨ (f x ≤ f z ∧ f z ≤ f y) := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  let S := ((f : M → ℝ) '' {z | gradFun G f z = 0}) ∩ Ioo (f p) (f q)
  have hs : IsCompact S :=
    ((critical_values_finite hc h.kahler h.soliton).inter_of_left _).isCompact
  obtain ⟨z,hz,hp,hq⟩ := H.interior_critical
  have hn : S.Nonempty := ⟨f z,⟨z,hz,rfl⟩,hp,hq⟩
  obtain ⟨_,⟨⟨x,hx,rfl⟩,hx'⟩,hl⟩ := hs.exists_isMinOn hn continuousOn_id
  obtain ⟨_,⟨⟨y,hy,rfl⟩,hy'⟩,hu⟩ := hs.exists_isMaxOn hn continuousOn_id
  refine ⟨x,y,hx,hy,hx'.1,hl (show f y ∈ S from ⟨⟨y,hy,rfl⟩,hy'⟩),hy'.2,fun w hw => ?_⟩
  by_cases h₁ : f w = f p
  · exact .inl h₁
  by_cases h₂ : f w = f q
  · exact .inr (.inl h₂)
  have hm : f w ∈ S := ⟨⟨w,hw,rfl⟩,lt_of_le_of_ne (H.range w).1 (Ne.symm h₁),
    lt_of_le_of_ne (H.range w).2 h₂⟩
  exact .inr (.inr ⟨hl hm,hu hm⟩)

end Soliton
end AncientKRF
end
