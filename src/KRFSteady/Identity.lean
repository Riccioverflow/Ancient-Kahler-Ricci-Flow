import KRFSteady.Gain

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

namespace Harnack.Steady
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets DifferentialGeometry.Analysis.Calculus
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family
open CovariantDerivative Realization
open scoped RealInnerProductSpace
open RankMP
open Minimum Ancient Strong
variable [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
  [NeZero (Module.finrank ℝ E)] {p : M}

theorem all_origins {a b c d m n : ℝ} (ha : 0 < a)
    (k : ∀ τ : ℝ, 0 < τ → 2*a * (b - c - 1/(2*τ)*d)^2 ≤
      0 + m/τ + n/τ^2) : b = c := by
  have t : Tendsto (fun τ : ℝ => 1/(2*τ)*d) atTop (𝓝 0) := by
    have e := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (d/2)
    rw [mul_zero] at e
    refine e.congr' (Eventually.of_forall fun τ => ?_)
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have h := t.const_sub (b-c)
  rw [sub_zero] at h
  have hl := limit_gain ((h.pow 2).const_mul (2*a)) k
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hl (by positivity)) (sq_nonneg _)))

theorem cov (hp : Positive S) (h : EternalKappaSolution S J κ) (peak : ScalarPeak S p)
    (t : ℝ) (x : M) (z : TangentSpace I x) :
    metricCov (S.metric t) (vector S t) x z = -ricciSharp (S.metric t) x z := by
  apply inner_ext_at (S.metric t) x
  intro w
  obtain ⟨W,hw,hn⟩ := exists_cov_zero_at_apply (metricCov (S.metric t)) x w
  subst w
  obtain ⟨a,ha,k⟩ := gain hp h peak t x W hn z
  rw [map_neg,neg_apply,inner_ricciSharp]
  exact (all_origins ha k).symm

end Harnack.Steady
end AncientKRF
