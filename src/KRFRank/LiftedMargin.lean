import KRFRank.DriftDerivative
import KRFRank.ReducedFrame

/-! # A margin for the lifted quadratic form and its first variation -/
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

def liftedMargin (G : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯) (b δ : ℝ)
    (x : M) (v : Tw x) (k : ℝ) : ℝ :=
  (f x-b)*liftedHess G f b x v k + δ*G.inner x v v

omit [T2Space M] in
theorem lifted_equal (hb : G.inner x (gradFun G f x) v = 2*k*(f x-b)) :
    liftedMargin G f b δ x v k = reducedMargin G f b δ x v := by
  rw [liftedMargin,lifted_square,reducedMargin,hb,sub_self]
  ring

omit [T2Space M] in
theorem drift_norm_deriv (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hu : ∀ᶠ t in 𝓝 (0:ℝ), Stationary G γ U t) (k : ℝ) :
    HasDerivAt (fun s => G.inner (γ s) (drift U k s) (drift U k s))
      (2*k*G.inner (γ 0) (Vγ 0) (U 0)) 0 := by
  have hv : ∀ᶠ t in 𝓝 (0:ℝ), Stationary G γ Vγ t :=
    Eventually.of_forall fun t => velocity_stationary hγ hg t
  have hd := (hasDerivAt_id' (0:ℝ)).mul_const k
  have h := ((hasDerivAt_const (0:ℝ) (G.inner (γ 0) (U 0) (U 0))).add
    ((hd.const_mul 2).mul_const (G.inner (γ 0) (Vγ 0) (U 0)))).add
    ((hd.pow 2).mul_const (G.inner (γ 0) (Vγ 0) (Vγ 0)))
  refine HasDerivAt.congr_deriv (h.congr_of_eventuallyEq ?_) ?_
  · filter_upwards [stationary_inner hγ hu hu,stationary_inner hγ hv hu,
      stationary_inner hγ hv hv] with s h₁ h₂ h₃
    simp only [drift,Pi.add_apply,Pi.pow_apply,map_add,map_smul,add_apply,
      smul_apply,smul_eq_mul,G.symm (γ s) (U s) (Vγ s),h₁,h₂,h₃]
    ring
  simp

theorem lifted_deriv (hs : gradientRicciSoliton G f 1)
    (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hu : ∀ᶠ t in 𝓝 (0:ℝ), Stationary G γ U t) (b δ k : ℝ) :
    HasDerivAt (fun s => liftedMargin G f b δ (γ s) (drift U k s) k)
      (slopeOn G f γ 0 * liftedHess G f b (γ 0) (U 0) k -
        (f (γ 0)-b) * dRic G (γ 0) (Vγ 0) (U 0) (U 0) +
        δ*(2*k*G.inner (γ 0) (Vγ 0) (U 0))) 0 := by
  have h := (((potential_deriv G f hγ 0).sub_const b).mul
    (drift_deriv hs hγ hg hu.self_of_nhds k b)).add
      ((drift_norm_deriv hγ hg hu k).const_mul δ)
  refine h.congr_deriv ?_
  simp only [drift_start]
  ring


end Soliton
end AncientKRF
end
