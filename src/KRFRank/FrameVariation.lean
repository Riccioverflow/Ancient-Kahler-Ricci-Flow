import KRFRank.SignedFrame

/-! # Parallel variation of the soliton Hessian on a moving family -/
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


omit [DecidableEq ι] [T2Space M] in
theorem stationary_combination (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hL : ∀ i, Stationary G γ (L i) 0) (c : ι → ℝ) :
    Stationary G γ (fun s => combination (fun i => L i s) c) 0 := by
  have hs (l : Finset ι) : Stationary G γ (fun s => ∑ i ∈ l, c i • L i s) 0 := by
    classical
    induction l using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty,zero_smul] using
        parallel_mul (0:ℝ) (velocity_stationary hγ hg 0)
    | @insert i l hi ih =>
      simp only [Finset.sum_insert hi]
      exact parallel_add (parallel_mul (c i) (hL i)) ih
  exact hs Finset.univ

theorem mixed_hess_deriv (hs : gradientRicciSoliton G f 1) (hγ : ContMDiff Iᵣ I₁ ∞ γ)
    (hu : Stationary G γ U 0) (hw : Stationary G γ W 0) :
    HasDerivAt (fun s => hessFun G f (γ s) (U s) (W s))
      (-dRic G (γ 0) D (U 0) (W 0)) 0 := by
  let Z : Fin 2 → ∀ s, Tw (γ s) := ![U,W]
  have hz (i) : Stationary G γ (Z i) 0 := by fin_cases i; exact hu; exact hw
  have h := stationary_derivative (HessField G f) hγ Z hz
  have he (s) : (fun i => Z i s) = vec2 (I := I₁) (U s) (W s) := by
    funext i; fin_cases i <;> rfl
  have he' : Fin.cons D (vec2 (I := I₁) (U 0) (W 0)) = vec3 (I := I₁) D (U 0) (W 0) := by
    funext i; fin_cases i <;> rfl
  have hh : metricNabla0S G (HessField G f) (γ 0) (vec3 D (U 0) (W 0)) =
      -dRic G (γ 0) D (U 0) (W 0) :=
    congrArg (fun T => T (γ 0) (vec3 (I := I₁) D (U 0) (W 0)))
      (gradientRicciSoliton_nablaHess_eq_neg_nablaRic hs)
  simp only [he,he',hh] at h
  simpa only [HessField,hessianSec_metricCov_eq_hessFun] using h

end Soliton
end AncientKRF
end
