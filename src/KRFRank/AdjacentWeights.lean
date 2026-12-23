import KRFRank.AdjacentOrder

/-! # Simultaneous order constraints at the two adjacent levels -/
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

theorem FastSlice.adjacent_weights (H : FastSlice h p q r) :
    ∃ x y, gradFun G f x = 0 ∧ gradFun G f y = 0 ∧
      f p < f x ∧ f x ≤ f y ∧ f y < f q ∧
      (∀ z, gradFun G f z = 0 → f z = f p ∨ f z = f q ∨ (f x ≤ f z ∧ f z ≤ f y)) ∧
      (∀ z, gradFun G f z = 0 → f z = f x → ∀ (v : Tw z) (b : ℝ),
        G.inner z v v = 1 → Weight G z v b → b < 0 →
        p ∈ fixedComponent (action h.kahler f (2*Real.pi/|b|)) z ∧
        ∃ k : ℕ, 0 < k ∧ f z - f p = 2*k*|b|) ∧
      (∀ z, gradFun G f z = 0 → f z = f y → ∀ (v : Tw z) (a : ℝ),
        G.inner z v v = 1 → Weight G z v a → 0 < a →
        q ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) z ∧
        ∃ k : ℕ, 0 < k ∧ f q - f z = 2*k*|a|) := by
  obtain ⟨x,y,hx,hy,hp,hl,hq,he⟩ := H.adjacent
  refine ⟨x,y,hx,hy,hp,hl,hq,he,?_,?_⟩
  · intro z hz hz₁ v b hv hw hb
    have hm (w : M) (h₀ : gradFun G f w = 0) (h₁ : 1*f w < 1*f z) : f w = f p := by
      rcases he w h₀ with ha|ha|ha
      · exact ha
      · linarith only [ha,h₁,hz₁,hl,hq]
      linarith only [ha.1,h₁,hz₁]
    obtain ⟨hc,k,hk,hb'⟩ := h.adjacent_order (.inl fun w => (H.range w).1)
      hz hm hv hw (by simpa using hb)
    exact ⟨hc,k,hk,by rw [abs_of_neg hb]; linarith only [hb']⟩
  intro z hz hz₁ v a hv hw ha
  have hm (w : M) (h₀ : gradFun G f w = 0) (h₁ : -1*f w < -1*f z) : f w = f q := by
    rcases he w h₀ with hb|hb|hb
    · linarith only [hb,h₁,hz₁,hp,hl]
    · exact hb
    linarith only [hb.2,h₁,hz₁]
  obtain ⟨hc,k,hk,ha'⟩ := h.adjacent_order (.inr fun w => (H.range w).2)
    hz hm hv hw (by simpa using ha)
  exact ⟨hc,k,hk,by rwa [abs_of_pos ha]⟩

end Soliton
end AncientKRF
end
