import KRFRank.DriftForm

/-! # Cancellation in the differentiated lifted quadratic form along a geodesic -/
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

def drift (U : ∀ s, Tw (γ s)) (k s : ℝ) : Tw (γ s) :=
  U s + (s*k) • Vγ s

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
theorem drift_start (U : ∀ s, Tw (γ s)) (k : ℝ) : drift U k 0 = U 0 := by
  simp [drift]

theorem drift_deriv_center (hs : gradientRicciSoliton G f 1)
    (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hu : Stationary G γ U t) (k b : ℝ) :
    HasDerivAt (fun s => liftedHess G f b (γ s) (U s + ((s-t)*k) • Vγ s) k)
      (-dRic G (γ t) (Vγ t) (U t) (U t)) t := by
  have hv := velocity_stationary hγ hg t
  have h₁ := hess_pair_at hs hγ hu hu
  have h₂ := hess_pair_at hs hγ hv hu
  have h₃ := hess_pair_at hs hγ hv hv
  have h₄ := grad_pair_deriv f hγ hu
  have h₅ := grad_pair_deriv f hγ hv
  have h₆ := potential_deriv G f hγ t
  have hd := ((hasDerivAt_id' t).sub_const t).mul_const k
  have h := (((h₁.add ((hd.const_mul 2).mul h₂)).add ((hd.pow 2).mul h₃)).sub
    ((h₄.add (hd.mul h₅)).const_mul (2*k))).add ((h₆.sub_const b).const_mul (2*k^2))
  refine HasDerivAt.congr_deriv (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)) ?_
  · unfold liftedHess
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      hessFun_symm_of_boundaryless G f.contMDiff (γ s) (U s) (Vγ s)]
    ring
  simp [slopeOn]
  ring

theorem drift_deriv (hs : gradientRicciSoliton G f 1)
    (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hu : Stationary G γ U t) (k b : ℝ) :
    HasDerivAt (fun s => liftedHess G f b (γ s) (drift U k s) k)
      (-dRic G (γ t) (Vγ t) (drift U k t) (drift U k t)) t := by
  have hw := parallel_add hu (parallel_mul (t*k) (velocity_stationary hγ hg t))
  apply (drift_deriv_center hs hγ hg hw k b).congr_of_eventuallyEq
  refine Eventually.of_forall fun s => ?_
  dsimp only [drift]
  rw [add_assoc,← add_smul,show t*k + (s-t)*k = s*k by ring]

end Soliton
end AncientKRF
end
