import KRFRank.FrameVariation

/-! # Strict improvement on a spectral subspace along the signed gradient -/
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
local notation "D" => mfderiv Iᵣ I₁ γ 0 (1:ℝ)


variable [CompactSpace M] [NeZero n]

omit [DecidableEq ι] in
theorem signed_rise (hk : IsKahler G J) (hs : gradientRicciSoliton G f 1)
    (hb : StrictBK G J) (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hn : gradFun G f (γ 0) ≠ 0) (hσ : σ ≠ 0)
    (hd : D = (-σ) • gradFun G f (γ 0))
    (hL : ∀ i, Stationary G γ (L i) 0)
    (he : ∀ c : ι → ℝ, ‖c‖ = 1 → combination (fun i => L i 0) c ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ c : ι → ℝ, ‖c‖ = 1 →
      σ * frameQuad c (frameHess G f (fun i => L i 0)) <
        σ * frameQuad c (frameHess G f (fun i => L i t)) := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let B := fun t => σ • frameHess G f (fun i => L i t)
  have hB : DifferentiableAt ℝ B 0 := by
    refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => ?_
    exact ((mixed_hess_deriv hs hγ (hL i) (hL j)).const_mul σ).differentiableAt
  have hd' (c : ι → ℝ) (hc : ‖c‖ = 1) : 0 < deriv (fun t => frameQuad c (B t)) 0 := by
    have hu := stationary_combination hγ hg hL c
    have ht := (mixed_hess_deriv hs hγ hu hu).const_mul σ
    have hk' : RiemannianMetricComplete G := by constructor; infer_instance
    simp only [B,map_smul,smul_eq_mul,frameHess_quad]
    rw [ht.deriv,hd,dRic_scaled,neg_mul,neg_neg,← mul_assoc,← sq]
    exact mul_pos (sq_pos_of_ne_zero hσ) (strict_gradient_ricci hk hk' hs hb hn (he c hc))
  simpa only [B,map_smul,smul_eq_mul] using uniform_quadratic_rise B hB hd'

end Soliton
end AncientKRF
end
