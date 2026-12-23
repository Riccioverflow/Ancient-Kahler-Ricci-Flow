import KRFRank.LogTest

/-! # Differentiating a smooth family of real interval integrals twice -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Topology Manifold ContDiff NNReal ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Exponential.Intrinsic
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Frankel
open Sphere.Ray
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {g : SmoothRiemannianMetric I M}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative


variable {c : ℝ → M} {L : ℝ} {V : ∀ t, TangentSpace I (c t)} {J : TangentJ I M}
  {hn : IsMetricNorm (I := I) (M := M) g} {A B : Set M}
local notation "vel" => fun t : ℝ => mfderiv Iᵣ I c t (1:ℝ)



theorem partial_contDiff {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (fun s => F (s,p.2)) p.1) := by
  have hd := (ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ × ℝ)).contDiff.comp
    (hF.fderiv_right (m := ∞) (by simp))
  have he : (fun p : ℝ × ℝ => deriv (fun s => F (s,p.2)) p.1) =
      (ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ × ℝ)) ∘ fderiv ℝ F :=
    funext fun p => (Coordinates.hasDerivAt_slice_fst (fun s t => F (s,t)) p.1 p.2
      (hF.differentiable (by simp) _)).deriv
  rw [he]
  exact hd

theorem integral_deriv {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (a b s : ℝ) :
    HasDerivAt (fun r => ∫ t in a..b, F (r,t))
      (∫ t in a..b, deriv (fun r => F (r,t)) s) s := by
  refine HasDerivAt.congr_deriv (hasDerivAt_intervalIntegral_fst_of_contDiff F
    (hF.of_le (by decide)) a b s) ?_
  apply intervalIntegral.integral_congr
  intro t _
  exact (Coordinates.hasDerivAt_slice_fst (fun s t => F (s,t)) s t
    (hF.differentiable (by simp) _)).deriv.symm

theorem integral_second {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (a b : ℝ) :
    TwoDerivs (fun r => ∫ t in a..b, F (r,t)) ∧
    Continuous (fun t => deriv (deriv (fun r => F (r,t))) 0) ∧
    deriv (deriv (fun r => ∫ t in a..b, F (r,t))) 0 =
      ∫ t in a..b, deriv (deriv (fun r => F (r,t))) 0 := by
  have he : deriv (fun r => ∫ t in a..b, F (r,t)) =
      fun s => ∫ t in a..b, deriv (fun r => F (r,t)) s :=
    funext fun s => (integral_deriv hF a b s).deriv
  have hh := integral_deriv (partial_contDiff hF) a b 0
  refine ⟨⟨fun s => (integral_deriv hF a b s).differentiableAt,?_⟩,?_,?_⟩
  · rw [he]
    exact hh.differentiableAt
  · exact (partial_contDiff (partial_contDiff hF)).continuous.comp
      (continuous_const.prodMk continuous_id)
  rw [he]
  exact hh.deriv


end AncientKRF.Frankel
end
