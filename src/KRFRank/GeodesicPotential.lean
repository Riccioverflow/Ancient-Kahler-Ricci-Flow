import KRFRank.ParallelSegment
import KRFRank.HessCurvature

/-! # Differentiating the potential on a complete geodesic -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open TwoPlanes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}
variable {U V : ∀ s, TangentSpace I (γ s)} {t : ℝ} {A : M ≃ₘ⟮I,I⟯ M}

open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation
variable {b : ℝ}

variable {f : C^∞⟮I,M;ℝ⟯}

local notation "D" => velocity (I := I) γ

omit [CompleteSpace E] in
theorem grad_pair_deriv (f : C^∞⟮I,M;ℝ⟯) (hc : ContMDiff Iᵣ I ∞ γ)
    (hu : Stationary g γ U t) :
    HasDerivAt (fun s => g.inner (γ s) (gradFun g f (γ s)) (U s))
      (hessFun g f (γ t) (D t) (U t)) t := by
  have h := stationary_derivative (duSec f f.contMDiff) hc (fun _ => U) (fun _ => hu)
  have he (s : ℝ) : duSec f f.contMDiff (γ s) (fun _ => U s) =
      g.inner (γ s) (gradFun g f (γ s)) (U s) := by
    rw [duSec_apply,differential1FormFun_apply_eq_mvfderiv,← inner_gradientFun g]
    rfl
  have hv : Fin.cons (D t) (fun _ : Fin 1 => U t) = vec2 (I := I) (D t) (U t) := by
    funext i; fin_cases i <;> rfl
  simp only [he,hv] at h
  rw [← hessianSec_metricCov_eq_hessFun g f.contMDiff]
  exact h

theorem hess_pair_deriv (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1)
    (hc : ContMDiff Iᵣ I ∞ γ) (hu : Stationary g γ U t) :
    let x := γ t
    let u := U t
    let z := gradFun g f x
    HasDerivAt (fun s => hessFun g f (γ s) (U s) (U s))
      (-(metricRm04 g x (vec4 u (D t) z u) + metricRm04 g x (vec4 (J x u) (D t) z (J x u)))) t := by
  have h := stationary_derivative (HessField g f) hc (fun _ => U) (fun _ => hu)
  have he (s : ℝ) : HessField g f (γ s) (fun _ => U s) =
      hessFun g f (γ s) (U s) (U s) := by
    have hz : (fun _ : Fin 2 => U s) = vec2 (I := I) (U s) (U s) := by
      funext i; fin_cases i <;> rfl
    rw [hz,HessField,hessianSec_metricCov_eq_hessFun]
  have hv : Fin.cons (D t) (fun _ : Fin 2 => U t) = vec3 (I := I) (D t) (U t) (U t) := by
    funext i; fin_cases i <;> rfl
  simp only [he,hv,hess_curvature hk hs] at h
  exact h

theorem grad_perpendicular (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1)
    (hc : ContMDiff Iᵣ I ∞ γ) (hg : IsGeodesic g γ) (hp : gradFun g f (γ 0) = 0)
    (t : ℝ) : g.inner (γ t) (gradFun g f (γ t)) (J (γ t) (D t)) = 0 := by
  let W (s : ℝ) := J (γ s) (D s)
  have hW (s : ℝ) : Stationary g γ W s := by
    have hd := velocity_stationary hc hg s
    obtain ⟨hJ,hJ'⟩ := Cover.rotate_along hk D s (hc.contMDiffAt.velocityLift (m := ∞) (by simp))
    exact ⟨((contMDiffAt_tangentField_iff (V := W)).mp hJ).2.differentiableAt (by simp),
      hJ'.trans (by rw [hd.2,map_zero])⟩
  have hz (x : M) (v : TangentSpace I x) : hessFun g f x v (J x v) = 0 := by
    have he := hs x (J x v) (J x (J x v))
    rw [hk.orthogonal,hk.ricci_J,hk.square,map_neg,
      hessFun_symm_of_boundaryless g f.contMDiff x (J x v) v] at he
    linarith only [he,hs x v (J x v)]
  have hd (s : ℝ) : HasDerivAt (fun r => g.inner (γ r) (gradFun g f (γ r)) (W r)) 0 s := by
    have h := grad_pair_deriv f hc (hW s)
    rwa [show hessFun g f (γ s) (D s) (W s) = 0 from hz _ _] at h
  have h := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) t 0
  simpa only [hp,map_zero,zero_apply] using h

end AncientKRF.Soliton
end
