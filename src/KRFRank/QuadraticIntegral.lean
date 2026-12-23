import KRFRank.LogTest

/-! # The endpoint bound for a quadratic variation -/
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



theorem quadratic_bound {a b r s L : ℝ} {i : ℝ → ℝ}
    (hl : 0 < L) (hb : 0 < b) (hc : ContinuousOn i (Icc 0 L))
    (hi : ∀ t ∈ Icc (0:ℝ) L, i t ≤ 2*a^2 - b*(r + 2*a*s*t + a^2*t^2))
    (hn : 0 ≤ 4*r + 4*a*s*L + a^2*L^2) :
    (∫ t in (0:ℝ)..L, i t) ≤ 2*a^2*L - b*L/6*(r + (r + 2*a*s*L + a^2*L^2)) := by
  let q := fun t : ℝ => 2*a^2 - b*(r + 2*a*s*t + a^2*t^2)
  let F := fun t : ℝ => 2*a^2*t - b*(r*t + a*s*t^2 + a^2/3*t^3)
  have hd (t : ℝ) : HasDerivAt F (q t) t := by
    have h := hasDerivAt_id' t
    refine HasDerivAt.congr_deriv ((h.const_mul (2*a^2)).sub
      ((((h.const_mul r).add ((h.pow 2).const_mul (a*s))).add
        ((h.pow 3).const_mul (a^2/3))).const_mul b)) ?_
    simp [q,hb.ne']
    ring
  have hq : IntervalIntegrable q volume 0 L :=
    (show Continuous q by unfold q; fun_prop).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hq
  refine (intervalIntegral.integral_mono_on hl.le
    (hc.intervalIntegrable_of_Icc hl.le) hq hi).trans ?_
  rw [he]
  unfold F
  linarith only [mul_nonneg (mul_pos hb hl).le hn]


end AncientKRF.Frankel
end
