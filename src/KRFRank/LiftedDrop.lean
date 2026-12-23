import KRFRank.MarginSign
import KRFRank.LiftedMargin

/-! # Decrease at the optimal lift in the signed gradient direction -/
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

variable [CompactSpace M] [NeZero n]

theorem lifted_drop (hk : IsKahler G J) (hs : gradientRicciSoliton G f 1)
    (hb : StrictBK G J) (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hu : ∀ᶠ s in 𝓝 (0:ℝ), Stationary G γ U s)
    (hn : gradFun G f (γ 0) ≠ 0) (hv : Vγ 0 = σ • gradFun G f (γ 0))
    (hσ : 0 < σ * (f (γ 0) - b)) (hδ : 0 ≤ δ)
    (hk' : G.inner (γ 0) (gradFun G f (γ 0)) (U 0) = 2*k*(f (γ 0)-b))
    (hu' : U 0 ≠ 0) (h₀ : reducedMargin G f b δ (γ 0) (U 0) ≤ 0) :
    deriv (fun s => liftedMargin G f b δ (γ s) (drift U k s) k) 0 < 0 := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  have hR := strict_gradient_ricci hk hc hs hb hn hu'
  have hp := metric_square_bound G (γ 0) _ (U 0) hn
  rw [← lifted_equal hk'] at h₀
  rw [(lifted_deriv hs hγ hg hu b δ k).deriv,slopeOn,hv,dRic_scaled,
    map_smul,smul_eq_mul,map_smul,smul_apply,smul_eq_mul]
  exact margin_sign hσ hδ (G.pos _ _ hn) hR hk' hp h₀


end Soliton
end AncientKRF
end
