import KRFRank.MatchedTrace

/-! # The Hessian and differential of the potential on a lifted tangent vector -/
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

def liftedHess (G : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯) (b : ℝ)
    (x : M) (v : Tw x) (k : ℝ) : ℝ :=
  hessFun G f x v v - 2*k*G.inner x (gradFun G f x) v + 2*k^2*(f x-b)

def reducedHess (G : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯) (b : ℝ)
    (x : M) (v : Tw x) : ℝ :=
  (f x-b)*hessFun G f x v v - (G.inner x (gradFun G f x) v)^2 / 2

omit [T2Space M] in
theorem lifted_square (G : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯) (b : ℝ)
    (x : M) (v : Tw x) (k : ℝ) :
    (f x-b)*liftedHess G f b x v k = reducedHess G f b x v +
      (G.inner x (gradFun G f x) v - 2*k*(f x-b))^2 / 2 := by
  unfold liftedHess reducedHess
  ring

omit [T2Space M] in
theorem lifted_bound (G : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯) (b : ℝ)
    (x : M) (v : Tw x) (k : ℝ) :
    reducedHess G f b x v ≤ (f x-b)*liftedHess G f b x v k := by
  rw [lifted_square]
  exact le_add_of_nonneg_right (by positivity)

theorem hess_pair_at (hs : gradientRicciSoliton G f 1) (hγ : ContMDiff Iᵣ I₁ ∞ γ)
    (hu : Stationary G γ U t) (hw : Stationary G γ W t) :
    HasDerivAt (fun s => hessFun G f (γ s) (U s) (W s))
      (-dRic G (γ t) (Vγ t) (U t) (W t)) t := by
  let Z : Fin 2 → ∀ s, Tw (γ s) := ![U,W]
  have hz (i) : Stationary G γ (Z i) t := by fin_cases i; exact hu; exact hw
  have h := stationary_derivative (HessField G f) hγ Z hz
  have he (s) : (fun i => Z i s) = vec2 (I := I₁) (U s) (W s) := by
    funext i; fin_cases i <;> rfl
  have he' : Fin.cons (Vγ t) (vec2 (I := I₁) (U t) (W t)) = vec3 (I := I₁) (Vγ t) (U t) (W t) := by
    funext i; fin_cases i <;> rfl
  have hh : metricNabla0S G (HessField G f) (γ t) (vec3 (Vγ t) (U t) (W t)) =
      -dRic G (γ t) (Vγ t) (U t) (W t) :=
    congrArg (fun T => T (γ t) (vec3 (I := I₁) (Vγ t) (U t) (W t)))
      (gradientRicciSoliton_nablaHess_eq_neg_nablaRic hs)
  simp only [he,he',hh] at h
  simpa only [HessField,hessianSec_metricCov_eq_hessFun] using h


end Soliton
end AncientKRF
end
