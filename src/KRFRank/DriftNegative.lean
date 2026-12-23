import KRFRank.DriftDerivative

/-! # Strict negativity after lifting an initially nonpositive direction -/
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

theorem drift_negative (hs : gradientRicciSoliton G f 1)
    (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hz : gradFun G f (γ 0) = 0) (ht : 0 < t)
    (hf : σ * f (γ 0) < σ * f (γ t))
    (hd : ∀ s ∈ Ioo (0:ℝ) t, ∀ w : Tw (γ s), w ≠ 0 →
      0 < σ * dRic G (γ s) (Vγ s) w w)
    (hu : ∀ s ∈ Icc (0:ℝ) t, Stationary G γ U s)
    (hn : ∀ s ∈ Ioo (0:ℝ) t, drift U k s ≠ 0)
    (h₀ : σ * hessFun G f (γ 0) (U 0) (U 0) ≤ 0) :
    reducedHess G f (f (γ 0)) (γ t) (drift U k t) < 0 := by
  let F := fun s => σ * liftedHess G f (f (γ 0)) (γ s) (drift U k s) k
  have h (s) (hs' : s ∈ Icc (0:ℝ) t) := (drift_deriv hs hγ hg (hu s hs') k (f (γ 0))).const_mul σ
  have hm : StrictAntiOn F (Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun s hs => (h s hs).continuousAt.continuousWithinAt)
    intro s hs'
    rw [(h s (interior_subset hs')).deriv,mul_neg,neg_lt_zero]
    rw [interior_Icc] at hs'
    exact hd s hs' _ (hn s hs')
  have hstart : F 0 ≤ 0 := by
    unfold F
    rw [drift_start,liftedHess,hz,map_zero]
    simpa using h₀
  have hstop := (hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht).trans_le hstart
  have hf' : 0 < σ * (f (γ t)-f (γ 0)) := by rw [mul_sub]; exact sub_pos.mpr hf
  have hσ := left_ne_zero_of_mul hf'.ne'
  apply lt_of_le_of_lt (lifted_bound G f _ _ _ k)
  apply neg_of_mul_neg_right _ (sq_pos_of_ne_zero hσ).le
  rw [show σ^2 * ((f (γ t) - f (γ 0)) * liftedHess G f (f (γ 0)) (γ t) (drift U k t) k) =
      (σ * (f (γ t)-f (γ 0))) * F t by unfold F; ring]
  exact mul_neg_of_pos_of_neg hf' hstop

end Soliton
end AncientKRF
end
