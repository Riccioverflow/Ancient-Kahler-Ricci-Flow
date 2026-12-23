import KRFRank.SpinJet
import KRFRank.SpinCompact

/-! # Simultaneous local improvement of the potential and a tested Ricci value -/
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
    {κ : ℝ}
variable {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply



open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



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

local notation "D" => mfderiv Iᵣ I₁

def improving (G : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯) (σ : ℝ) (x : M) (v : Tw x) :=
  (gradFun G f x ≠ 0 ∧ σ ≠ 0 ∧ v = σ • gradFun G f x) ∨
    (gradFun G f x = 0 ∧ ∃ a : ℝ, Weight G x v a ∧ G.inner x v v = 1 ∧ 0 < σ*a)

omit [CompactSpace M] in
theorem dRic_scaled (s : ℝ) (v u : Tw x) :
    dRic G x (s • v) u u = s * dRic G x v u u := by
  have h₁ : Function.update (vec3 (I := I₁) v u u) 0 (s • v) = vec3 (I := I₁) (s • v) u u := by
    funext j; fin_cases j <;> rfl
  have h₂ : Function.update (vec3 (I := I₁) v u u) 0 v = vec3 (I := I₁) v u u := by
    funext j; fin_cases j <;> rfl
  simpa only [dRic,h₁,h₂,smul_eq_mul] using
    (metricNabla0S G (metricRicci G) x).map_update_smul (vec3 v u u) 0 s v

variable [NeZero n] {γ : ℝ → M} {U : ∀ s, TangentSpace (𝓡 n) (γ s)}

theorem improving.along (hk : IsKahler G J) (hs : gradientRicciSoliton G f 1)
    (hb : StrictBK G J) (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hi : improving G f σ (γ 0) (D γ 0 (1:ℝ)))
    (hu : G.inner (γ 0) (U 0) (U 0) = 1)
    (hU : ∀ᶠ t in 𝓝 (0:ℝ), Stationary G γ U t) :
    (∀ᶠ t in 𝓝[>] (0:ℝ), σ * f (γ 0) < σ * f (γ t)) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), σ * ricciTensor G (γ 0) (U 0) (U 0) <
        σ * ricciTensor G (γ t) (U t) (U t) := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  have h₁ := potential_deriv G f hγ 0
  obtain ⟨h₂,h₃⟩ := ricci_jet hγ hg hU
  have h₄ := function_second hγ hg f.contMDiff
  rcases hi with ⟨hn,hσ,he⟩|⟨hz,a,hw,hv,ha⟩
  · constructor
    · refine right_rise h₁ ?_
      unfold slopeOn velocity
      rw [he,map_smul,smul_eq_mul,← mul_assoc,← sq]
      exact mul_pos (sq_pos_of_ne_zero hσ) (G.pos _ _ hn)
    refine right_rise h₂ ?_
    rw [he,dRic_scaled,← mul_assoc,← sq]
    exact mul_pos (sq_pos_of_ne_zero hσ) (strict_gradient_ricci hk hc hs hb hn (unit_nonzero hu))
  have hz' : gradientFun G f (γ 0) = 0 := hz
  constructor
  · have hd : slopeOn G f γ 0 = 0 := by rw [slopeOn,hz,map_zero]; rfl
    refine second_rise h₄ (h₁.congr_deriv hd) ?_
    rw [weight_hess_eval hs hw,hv,mul_one]
    exact ha
  have hd : dRic G (γ 0) (D γ 0 (1:ℝ)) (U 0) (U 0) = 0 := by
    rw [soliton_dRic hk hc hs,(hk.identities _).line_diag (paperRm_smul G _),hz',map_zero]
  refine second_rise h₃ (h₂.congr_deriv hd) ?_
  rw [weight_hessian hk hc hs hz' hw,← mul_assoc]
  exact mul_pos ha (hb _ _ _ (unit_nonzero hu) (unit_nonzero hv))

end Soliton
end AncientKRF
end
