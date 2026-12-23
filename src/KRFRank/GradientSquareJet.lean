import KRFRank.CriticalSlot
import KRFRank.SolitonPair

/-! # The square of the gradient has a positive transverse Hessian -/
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
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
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
variable {a : ℝ}
local notation "G" => (fun s => gradFun g f (γ s))

omit [BoundarylessManifold I M] in
theorem grad_square_along (hs : gradientRicciSoliton g f 1)
    (hc : ContMDiff Iᵣ I ∞ γ) (t : ℝ) :
    HasDerivAt (fun s => f (γ s) - metricScalarAt g (γ s))
      (2 * hessFun g f (γ t) (D t) (G t)) t := by
  let R : C^∞⟮I,M;ℝ⟯ := ⟨metricScalarAt g,metricScalar_smooth g⟩
  have he : slopeOn g R γ t = 2 * ricciTensor g (γ t) (G t) (D t) := by
    change g.inner (γ t) (gradientFun g (metricScalarAt g) (γ t)) (D t) = _
    rw [← differential1FormFun_apply_eq_inner_gradientFun,
      gradientRicciSoliton_differential_scalar hs]
  refine ((potential_deriv g f hc t).sub (potential_deriv g R hc t)).congr_deriv ?_
  rw [he,ricciTensor_symm]
  unfold slopeOn
  rw [g.symm (γ t) (gradFun g f (γ t)) (D t)]
  linarith only [hs (γ t) (D t) (G t)]

omit [CompleteSpace E] in
theorem Weight.grad_square_second (hv : Weight g (γ 0) (D 0) a)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hc : ContMDiff Iᵣ I ∞ γ)
    (hg : IsGeodesic g γ) (hp : gradFun g f (γ 0) = 0) :
    HasDerivAt (fun t => 2 * hessFun g f (γ t) (D t) (G t))
      (2 * a^2 * g.inner (γ 0) (D 0) (D 0)) 0 := by
  let Y : Fin 2 → ∀ s, TangentSpace I (γ s) := ![D,G]
  have hy (i) : DifferentiableAt ℝ (chartRepAt (I := I) γ (Y i) 0) 0 := by
    fin_cases i
    · exact (velocity_stationary hc hg 0).1
    exact grad_along_diff g f hc 0
  have h := tensor_zero_slot (g := g) (HessField g f) hc Y hy 1 hp
  have hd : covDerivAlong (I := I) g γ (Y 1) 0 = a • D 0 := hv.grad_along hk hs hc
  have he (t : ℝ) : (fun i => Y i t) = vec2 (I := I) (D t) (G t) := by
    funext i; fin_cases i <;> rfl
  have he' : Function.update (fun i => Y i 0) 1 (a • D 0) =
      vec2 (I := I) (D 0) (a • D 0) := by
    funext i; fin_cases i <;> rfl
  rw [hd,he'] at h
  simp only [he,HessField,hessianSec_metricCov_eq_hessFun] at h
  have hl := hs (γ 0) (D 0) (D 0)
  rw [← inner_ricciSharp,hv,map_smul,smul_apply,smul_eq_mul] at hl
  refine (h.const_mul 2).congr_deriv ?_
  rw [map_smul,smul_eq_mul]
  linear_combination 2*a * hl

end AncientKRF.Soliton
end
