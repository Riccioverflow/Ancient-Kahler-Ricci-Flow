import FullKRF.PicBlock

/-! # Positive Ricci makes all orthogonal zero-plane projections commute -/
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
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open CurvatureTrace Continuation
open DifferentialGeometry.Geometry.Metric
namespace Jacobi
local notation "EndX" => Tx →L[ℝ] Tx
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "FEnd" => Eₙ →L[ℝ] Eₙ
variable {y z₀ : M} {P Q : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    {A : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) y}
    {S : Set M} {X : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → SmoothField (𝓡 n) M}
    {L : ∀ y : M, TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y}

omit [SigmaCompactSpace M]
local notation "Tₓ" => paperRm G x

theorem Block.slots (hp : Block G (x := x) P) (hx : NullAlgebra G x) :
    (∀ u v a b, Tₓ (P u) v a b = Tₓ u (P v) a b) ∧
    (∀ u v a b, Tₓ (P u) v a b = Tₓ u v (P a) b) := by
  have h := Eternal.algebraic G x
  have he (u v a b : Tx) : Tₓ (P u) v a b = Tₓ (P u) (P v) a b := by
    have hz := (hx _ _ (hp.mixed u v)).row a b
    rw [sub_eq_add_neg,h.add_two,neg₂ h] at hz
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hz)
  have hf (u v a b : Tx) : Tₓ (P u) v a b = Tₓ u (P v) a b := by
    rw [he u v,h.anti_first (P u),h.anti_first u,he v u]
  have hl (u v a b : Tx) : Tₓ u v (P a) b = Tₓ u v a (P b) := by
    rw [h.pair_swap u,hf,h.pair_swap]
  refine ⟨hf,fun u v a b => ?_⟩
  have h₁ := h.bianchi (P u) v a b
  have h₂ := h.bianchi u (P v) a b
  have h₃ := h.bianchi u v (P a) b
  have h₄ := h.bianchi u v a (P b)
  rw [← hf a,hl] at h₁
  rw [← hf u,hl] at h₂
  rw [← hf v,hl] at h₃
  rw [hl]
  linarith only [h₁,h₂,h₃,h₄]

def Commuting (G : SmoothRiemannianMetric Iₙ M) : Prop :=
  ∀ (x : M) (P Q : TangentSpace Iₙ x →L[ℝ] TangentSpace Iₙ x),
    Block G (x := x) P → Block G (x := x) Q → ∀ u, P (Q u) = Q (P u)

theorem commuting_of_positive (ha : ∀ y, NullAlgebra G y)
    (hr : ∀ y, ∀ v : TangentSpace Iₙ y, v ≠ 0 → 0 < ricciTensor G y v v) :
    Commuting G := by
  intro x P Q hp hq u
  have h₁ := (hp.slots (ha x)).1
  have h₂ := (hq.slots (ha x)).2
  by_contra hn
  let w := P (Q u) - Q (P u)
  have hh := hr x w (sub_ne_zero.mpr hn)
  obtain ⟨e,he⟩ := exists_orthonormal_basis G x
  rw [← metricRicciAt_apply_eq_ricciTensor,← sectional_trace G x w e he] at hh
  have hz (v : TangentSpace Iₙ x) : paperRm G x w v w v = 0 := by
    have h := Eternal.algebraic G x
    unfold w
    rw [sub_eq_add_neg,h.add_left,neg₁ h,h₁,h₂,h₂,h₁,add_neg_cancel]
  exact hh.ne' (Finset.sum_eq_zero fun i _ => hz (e i))

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
