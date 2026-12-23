import KRFRadial.Angular

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Radial
open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.LieDerivative
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open Harnack Harnack.Steady Harnack.Minimum
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
  {p : M} {X : SmoothField I M}
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open Orbit
local notation "I₀" => 𝓘(ℝ,E)

structure Chart (g : SmoothRiemannianMetric I M) (F : E → M) (R : ℝ) : Prop where
  smooth : ContMDiff I₀ I ∞ F
  localDiff : IsLocalDiffeomorphOn I₀ I ∞ F (Metric.ball 0 R)
  inj : InjOn F (Metric.ball 0 R)
  bounds : ∀ z ∈ Metric.ball 0 R, ∀ v : E,
    1/2 * ‖v‖^2 ≤ g.inner (F z) (mfderiv I₀ I F z v) (mfderiv I₀ I F z v) ∧
      g.inner (F z) (mfderiv I₀ I F z v) (mfderiv I₀ I F z v) ≤ 2 * ‖v‖^2

variable [SigmaCompactSpace M] {h : EternalKappaSolution S J κ}

set_option maxHeartbeats 600000 in
theorem obstruction (d : Harnack.Steady.Reduction S h p) (peak : ScalarPeak S p)
    {F : E → M} {R : ℝ} (hc : Chart (S.metric 0) F R) {γ : ℝ → M}
    (hg : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ) (hX : IsMIntegralCurve γ (angular d))
    {T : ℝ} (hT : 0 < T) (hr : γ T = γ 0)
    (hball : ∀ t ∈ Icc 0 T, γ t ∈ F '' Metric.ball 0 R)
    {δ : ℝ} (hδ : δ ≤ 1/2) (he : δ * (2*R^2+4) ≤ 1/4)
    (hd : ∀ z ∈ Metric.ball 0 R, S.scalar 0 (F z) ≤ δ) : False := by
  let g := S.metric 0
  refine no_chart (dualForm g (angular d)) F hc.smooth hc.localDiff hc.inj (angular d)
    hg hX hT hr hball ?_ ?_
  · intro z hz
    have q := angular_norm d (F z)
    exact (show 1/2 ≤ g.inner (F z) (angular d (F z)) (angular d (F z)) by
      unfold g
      linarith only [q,hd z hz,hδ])
  intro z hz v hv s hs
  have v1 := (hc.bounds z hz v).1
  rw [hv] at v1
  have v2 : ‖(v:E)‖^2 ≤ 2 := by
    linarith! only [v1,angular_norm d (F z),(peak.bounds 0 (F z)).1]
  have uz : ‖z‖ < R := by simpa only [Metric.mem_ball,dist_zero_right] using hz
  have sz : s • z ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) uz
  apply (exterior_angular d _ _ _).trans
  refine le_trans ?_ he
  refine (mul_le_mul_of_nonneg_left ?_ (peak.bounds 0 _).1).trans
    (mul_le_mul_of_nonneg_right (hd _ sz) (by positivity))
  linarith! only [(hc.bounds _ sz z).2,(hc.bounds _ sz v).2,
    sq_le_sq₀ (norm_nonneg z) ((norm_nonneg z).trans uz.le) |>.mpr uz.le,v2]

end Radial
end AncientKRF
