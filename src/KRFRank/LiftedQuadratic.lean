import KRFRank.LiftedDrop
import KRFRank.BilinearDrop
import KRFRank.DriftLinear

/-! # The lifted margin as a bilinear form in frame coordinates -/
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


variable {ι : Type} [Fintype ι] [DecidableEq ι] {δ : ℝ}
  {e : ι → TangentSpace (𝓡 n) x}


open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates
variable {γ : ℝ → M} {U W : ∀ s, TangentSpace (𝓡 n) (γ s)}
    {L : ι → ∀ s, TangentSpace (𝓡 n) (γ s)}
local notation "Vγ" => velocity (I := I₁) γ
variable {k : ℝ}

def liftedQ (G : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯) (b δ : ℝ)
    (F : (ι → ℝ) →ₗ[ℝ] Tw x) (K : (ι → ℝ) →ₗ[ℝ] ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ (fun v w => (f x-b) * (hessFun G f x (F v) (F w) -
    2*K v * G.inner x (gradFun G f x) (F w) + 2*(K v * K w)*(f x-b)) +
    δ * G.inner x (F v) (F w)) ?_ ?_ ?_ ?_ <;>
    intros <;> simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      add_apply,smul_apply,smul_eq_mul] <;> ring

omit [T2Space M] [DecidableEq ι] [Fintype ι] in
theorem liftedQ_apply (G : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯) (b δ : ℝ)
    (F : (ι → ℝ) →ₗ[ℝ] Tw x) (K : (ι → ℝ) →ₗ[ℝ] ℝ) (c : ι → ℝ) :
    liftedQ G f b δ F K c c = liftedMargin G f b δ x (F c) (K c) := by
  rw [liftedMargin,liftedHess,sq]
  rfl

omit [T2Space M] [DecidableEq ι] in
theorem reduced_of_lifted {F : (ι → ℝ) →ₗ[ℝ] Tw x} {K : (ι → ℝ) →ₗ[ℝ] ℝ}
    (h : ∀ c, ‖c‖ = 1 → liftedQ G f b δ F K c c < 0) :
    ∀ c, c ≠ 0 → reducedMargin G f b δ x (F c) < 0 := by
  intro c hc
  have hn := norm_pos_iff.mpr hc
  have hd := h (‖c‖⁻¹ • c) (norm_smul_inv_norm hc)
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at hd
  have ht := neg_of_mul_neg_right (neg_of_mul_neg_right hd (inv_nonneg.mpr hn.le))
    (inv_nonneg.mpr hn.le)
  rw [liftedQ_apply,liftedMargin] at ht
  exact lt_of_le_of_lt (add_le_add_left (lifted_bound G f b x (F c) (K c)) _) ht


end Soliton
end AncientKRF
end
