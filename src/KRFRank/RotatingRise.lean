import KRFRank.RotatingRicci

/-! # Simultaneous improvement of the Ricci form in every direction of a frame -/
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
theorem improving.quadratic (hk : IsKahler G J) (hs : gradientRicciSoliton G f 1)
    (hb : StrictBK G J) (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hi : improving G f σ (γ 0) D)
    (hL : ∀ i, ∀ᶠ t in 𝓝 (0:ℝ), Stationary G γ (L i) t)
    (he : ∀ c : ι → ℝ, ‖c‖ = 1 → combination (fun i => L i 0) c ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ c : ι → ℝ, ‖c‖ = 1 →
      σ * frameQuad c (frameRic G (fun i => L i 0)) <
        σ * frameQuad c (frameRic G (fun i => L i t)) := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  let B (t : ℝ) := frameRic G (fun i => L i t)
  have hB (i j : ι) : ∃ a, AtSecond (fun t => B t i j) a :=
    mixed_ricci_jet hγ hg (hL i) (hL j)
  have hU (c : ι → ℝ) : ∀ᶠ t in 𝓝 (0:ℝ),
      Stationary G γ (fun s => combination (fun i => L i s) c) t :=
    (eventually_all.mpr hL).mono fun _ ht => stationary_sum_at hγ hg ht c
  rcases hi with ⟨hn,hσ,he'⟩|⟨hz,a,hw,hv,ha⟩
  · obtain ⟨d,hd,_⟩ := matrix_second B hB
    have hd₀ := hd.self_of_nhds.differentiableAt
    have ht (c : ι → ℝ) (hc' : ‖c‖ = 1) :
        0 < deriv (fun t => frameQuad c (σ • B t)) 0 := by
      obtain ⟨hr,_⟩ := ricci_jet hγ hg (hU c)
      simp only [B,map_smul,smul_eq_mul,frameRic_quad]
      rw [(hr.const_mul σ).deriv,he',dRic_scaled,← mul_assoc,← sq]
      exact mul_pos (sq_pos_of_ne_zero hσ) (strict_gradient_ricci hk hc hs hb hn (he c hc'))
    simpa only [B,map_smul,smul_eq_mul] using
      uniform_quadratic_rise (fun t => σ • B t) (hd₀.const_smul σ) ht
  refine uniform_second_rise B σ hB fun c hc' => ?_
  have hz' : gradientFun G f (γ 0) = 0 := hz
  obtain ⟨h₁,h₂⟩ := ricci_jet hγ hg (hU c)
  simp only [B,frameRic_quad]
  refine ⟨h₁.congr_deriv ?_,_,h₂,?_⟩
  · rw [soliton_dRic hk hc hs,(hk.identities _).line_diag (paperRm_smul G _),hz',map_zero]
  rw [weight_hessian hk hc hs hz' hw,← mul_assoc]
  exact mul_pos ha (hb _ _ _ (he c hc') (unit_nonzero hv))

end Soliton
end AncientKRF
end
