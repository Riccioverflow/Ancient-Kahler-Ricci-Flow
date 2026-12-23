import KRFRank.CriticalDirections

/-! # Fixed velocities and transported normal directions -/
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

open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

theorem velocity_return [CompactSpace M] (hk : IsKahler G J) (hs : gradientRicciSoliton G f 1)
    (hγ : ContMDiff Iᵣ I₁ ∞ γ) (hg : IsGeodesic G γ)
    (hfix : ∀ s, action hk f t (γ s) = γ s)
    (hv : Vγ 0 ∈ returnSpace (action hk f t) (γ 0)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Vγ s ∈ returnSpace (action hk f t) (γ s) := by
  let W (s : ℝ) := J (γ s) (Vγ s)
  have hW (s : ℝ) : Stationary G γ W s := by
    have hd := velocity_stationary hγ hg s
    obtain ⟨hJ,hJ'⟩ := Cover.rotate_along hk Vγ s (hγ.contMDiffAt.velocityLift (m := ∞) (by simp))
    exact ⟨((contMDiffAt_tangentField_iff (V := W)).mp hJ).2.differentiableAt (by simp),
      hJ'.trans (by rw [hd.2,map_zero])⟩
  have h := (turns_zero (J := J)).mpr hv
  exact (h.transport hγ (action_isometry hk hs t) hfix (U := Vγ)
    (Eventually.of_forall fun s => ⟨velocity_stationary hγ hg s,hW s⟩)).mono
      fun _ hs => turns_zero.mp hs

omit [T2Space M] in
theorem drift_nonzero (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (hv : G.inner x v v = 1) (ho : ∀ i, G.inner x v (e i) = 0)
    {c : ι → ℝ} (hc : (c,k) ≠ (0,0)) (ht : 0 < t) :
    combination e c + (t*k) • v ≠ 0 := by
  intro h
  have hh := congrArg (G.inner x v) h
  simp only [combination,map_add,map_sum,map_smul,ho,hv,smul_eq_mul,mul_zero,
    Finset.sum_const_zero,zero_add,mul_one,map_zero] at hh
  have hk := (mul_eq_zero.mp hh).resolve_left ht.ne'
  rw [hk,mul_zero,zero_smul,add_zero] at h
  have he' : c = 0 := by
    funext i
    have hl := combination_coeff he c i
    rw [h,map_zero] at hl
    exact hl.symm
  exact hc (Prod.ext he' hk)

end Soliton
end AncientKRF
end
