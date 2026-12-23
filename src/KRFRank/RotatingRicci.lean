import KRFRank.AdjacentWeights
import KRFRank.SecondRise

/-! # Ricci quadratic forms in a transported family of rotation vectors -/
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


def frameRic (G : SmoothRiemannianMetric I₁ M) (e : ι → Tw x) : ι → ι → ℝ :=
  fun i j => ricciTensor G x (e i) (e j)

omit [DecidableEq ι] in
theorem frameRic_quad (G : SmoothRiemannianMetric I₁ M) (e : ι → Tw x) (c : ι → ℝ) :
    frameQuad c (frameRic G e) = ricciTensor G x (combination e c) (combination e c) := by
  let B := LinearMap.mk₂ ℝ (fun v w : Tw x => ricciTensor G x v w)
    (fun u v w => by simp) (fun a v w => by simp) (fun v u w => by simp) (fun v a w => by simp)
  change frameQuad c (fun i j => B (e i) (e j)) = B (combination e c) (combination e c)
  rw [frameQuad_apply]
  unfold combination
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates
variable {γ : ℝ → M} {U W : ∀ s, TangentSpace (𝓡 n) (γ s)}
    {L : ι → ∀ s, TangentSpace (𝓡 n) (γ s)}
local notation "D" => mfderiv Iᵣ I₁ γ 0 (1:ℝ)


omit [DecidableEq ι] [T2Space M] in
theorem stationary_sum_at (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    {s : ℝ} (hL : ∀ i, Stationary G γ (L i) s) (c : ι → ℝ) :
    Stationary G γ (fun t => combination (fun i => L i t) c) s := by
  have hs (l : Finset ι) : Stationary G γ (fun t => ∑ i ∈ l, c i • L i t) s := by
    classical
    induction l using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty,zero_smul] using
        parallel_mul (0:ℝ) (velocity_stationary hγ hg s)
    | @insert i l hi ih =>
      simp only [Finset.sum_insert hi]
      exact parallel_add (parallel_mul (c i) (hL i)) ih
  exact hs Finset.univ

theorem mixed_ricci_jet (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hU : ∀ᶠ s in 𝓝 (0:ℝ), Stationary G γ U s)
    (hW : ∀ᶠ s in 𝓝 (0:ℝ), Stationary G γ W s) :
    ∃ a : ℝ, AtSecond (fun s => ricciTensor G (γ s) (U s) (W s)) a := by
  let Z : Fin 2 → ∀ t, Tw (γ t) := ![U,W]
  have hl : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, Stationary G γ (Z i) s := by
    filter_upwards [hU,hW] with s hu hw
    intro i
    fin_cases i
    · exact hu
    exact hw
  have d := stationary_second_two (metricRicci G) hγ hg Z hl
  have hv (t) : (fun i => Z i t) = vec2 (I := I₁) (U t) (W t) := by
    funext i; fin_cases i <;> rfl
  simp only [hv,metricRicci_apply,metricRicciAt_apply_eq_ricciTensor] at d
  exact ⟨_,d⟩

end Soliton
end AncientKRF
end
