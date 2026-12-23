import KRFRank.SecondSlope
import KRFRank.RotatingRise

/-! # Derivative of Ricci on a full transported frame near a critical point -/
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

theorem moving_ricci_deriv (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hU : Stationary G γ U t) :
    HasDerivAt (fun s => ricciTensor G (γ s) (U s) (U s))
      (dRic G (γ t) (Vγ t) (U t) (U t)) t := by
  let Z : Fin 2 → ∀ s, Tw (γ s) := fun _ => U
  have h := stationary_derivative (metricRicci G) hγ Z (fun _ => hU)
  have he (s) : (fun i => Z i s) = vec2 (I := I₁) (U s) (U s) := by
    funext i; fin_cases i <;> rfl
  have he' : Fin.cons (Vγ t) (vec2 (I := I₁) (U t) (U t)) =
      vec3 (I := I₁) (Vγ t) (U t) (U t) := by
    funext i; fin_cases i <;> rfl
  simp only [he,he',metricRicci_apply,metricRicciAt_apply_eq_ricciTensor] at h
  exact h

variable [CompactSpace M] [NeZero n]

omit [DecidableEq ι] in
theorem critical_slope_frame (hk : IsKahler G J) (hs : gradientRicciSoliton G f 1)
    (hb : StrictBK G J) (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hz : gradFun G f (γ 0) = 0) (hw : Weight G (γ 0) (Vγ 0) a)
    (hv : G.inner (γ 0) (Vγ 0) (Vγ 0) = 1) (ha : 0 < σ*a)
    (hL : ∀ i, ∀ᶠ t in 𝓝 (0:ℝ), Stationary G γ (L i) t)
    (he : ∀ c : ι → ℝ, ‖c‖ = 1 → combination (fun i => L i 0) c ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ c : ι → ℝ, c ≠ 0 →
      0 < σ * dRic G (γ t) (Vγ t) (combination (fun i => L i t) c)
        (combination (fun i => L i t) c) := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  let B (t : ℝ) := frameRic G (fun i => L i t)
  have hB (i j : ι) : ∃ a, AtSecond (fun t => B t i j) a :=
    mixed_ricci_jet hγ hg (hL i) (hL j)
  have hU (c : ι → ℝ) : ∀ᶠ t in 𝓝 (0:ℝ),
      Stationary G γ (fun s => combination (fun i => L i s) c) t :=
    (eventually_all.mpr hL).mono fun _ ht => stationary_sum_at hγ hg ht c
  have hp (c : ι → ℝ) (hc' : ‖c‖ = 1) :
      HasDerivAt (fun t => frameQuad c (B t)) 0 0 ∧
      ∃ a, AtSecond (fun t => frameQuad c (B t)) a ∧ 0 < σ*a := by
    have hz' : gradientFun G f (γ 0) = 0 := hz
    obtain ⟨h₁,h₂⟩ := ricci_jet hγ hg (hU c)
    simp only [B,frameRic_quad]
    refine ⟨h₁.congr_deriv ?_,_,h₂,?_⟩
    · rw [soliton_dRic hk hc hs,(hk.identities _).line_diag (paperRm_smul G _),hz',map_zero]
    rw [weight_hessian hk hc hs hz' hw,← mul_assoc]
    exact mul_pos ha (hb _ _ _ (he c hc') (unit_nonzero hv))
  filter_upwards [uniform_second_slope B σ hB hp,
    (eventually_all.mpr hL).filter_mono nhdsWithin_le_nhds] with t ht hl
  intro c hc'
  have h := ht c hc'
  simp only [B,frameRic_quad] at h
  rw [(moving_ricci_deriv hγ (stationary_sum_at hγ hg hl c)).deriv] at h
  exact h

end Soliton
end AncientKRF
end
