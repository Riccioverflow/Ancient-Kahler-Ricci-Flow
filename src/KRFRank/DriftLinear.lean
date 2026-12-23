import KRFRank.DriftSpace

/-! # The optimal coefficient and its linear transport -/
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

def columnMap (e : ι → Tw x) : (ι → ℝ) →ₗ[ℝ] Tw x where
  toFun := combination e
  map_add' := by
    intro z w
    simp only [combination,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro d z
    simp only [combination,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

def liftCoeff (G : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯) (b : ℝ)
    (e : ι → Tw x) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  (2*(f x-b))⁻¹ • ((G.inner x (gradFun G f x)).toLinearMap.comp (columnMap e))

omit [T2Space M] [DecidableEq ι] in
theorem liftCoeff_eq (h : f x-b ≠ 0) (c : ι → ℝ) :
    G.inner x (gradFun G f x) (combination e c) = 2*liftCoeff G f b e c*(f x-b) := by
  change _ = 2*((2*(f x-b))⁻¹*G.inner x (gradFun G f x) (combination e c))*(f x-b)
  field_simp

def driftMap (L : ι → ∀ s, Tw (γ s)) (K : (ι → ℝ) →ₗ[ℝ] ℝ) (s : ℝ) :
    (ι → ℝ) →ₗ[ℝ] Tw (γ s) :=
  (driftSpace (fun i => L i s) (Vγ s) s).comp (LinearMap.id.prod K)

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [DecidableEq ι] in
theorem driftMap_apply (L : ι → ∀ s, Tw (γ s)) (K : (ι → ℝ) →ₗ[ℝ] ℝ)
    (s : ℝ) (c : ι → ℝ) :
    driftMap L K s c = drift (U := fun s => combination (fun i => L i s) c) (K c) s := rfl

omit [T2Space M] in
theorem combination_ne_zero (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    {c : ι → ℝ} (hc : ‖c‖ = 1) : combination e c ≠ 0 := by
  intro h
  have h₀ : c = 0 := funext fun i => (combination_coeff he c i).symm.trans (by rw [h,map_zero]; rfl)
  simp [h₀] at hc


end Soliton
end AncientKRF
end
