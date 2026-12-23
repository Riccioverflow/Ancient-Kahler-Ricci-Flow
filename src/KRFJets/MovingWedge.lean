import KRFJets.Time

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

namespace Harnack.Jets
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

omit [I.Boundaryless] in
theorem moving_skew (g : SmoothRiemannianMetric I M) (A B : ℝ → TF 1)
    (x : M) (t c : ℝ) (ha : Moves g A x t c) (hb : Moves g B x t (-c))
    (hn : d1 g (A t) x = 0) (v : Fin 2 → TangentSpace I x) :
    HasDerivAt (fun r => skewField (A r) (B r) x v)
      ((lap g (skewField (A t) (B t)) x - act g (skewField (A t) (B t)) x) v) t := by
  suffices ∀ y z : TangentSpace I x,
      HasDerivAt (fun r => skewField (A r) (B r) x (vec2 y z))
        (lap g (skewField (A t) (B t)) x (vec2 y z) -
          act g (skewField (A t) (B t)) x (vec2 y z)) t by
    have eq : v = vec2 (v 0) (v 1) := by funext i; fin_cases i <;> rfl
    rw [eq]
    exact this _ _
  intro y z
  simp only [skew_lap g _ _ x hn,act_two,skew_eval]
  have h := (((ha (one y)).mul (hb (one z))).sub
    ((hb (one y)).mul (ha (one z)))).div_const 2
  simp only [speed_one] at h
  convert h using 1
  ring

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem skew_swap (A B : TF 1) (x : M) (y z : TangentSpace I x) :
    skewField A B x (vec2 y z) = - skewField A B x (vec2 z y) := by
  rw [skew_eval,skew_eval]
  ring

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem skew_jacobi (g : SmoothRiemannianMetric I M) (A B : TF 1) (x : M)
    (τ : ℝ) (h : d1 g A x = 0)
    (hb : ∀ y z, d1 g B x (vec2 y z) =
      -metricRicci g x (vec2 y z) - (1/(2*τ)) * g.inner x y z) (u y z : TangentSpace I x) :
    totalNabla0SFun 2 (metricCov g) (skewField A B) x (vec3 u y z) =
      1/2 * (metricRicci g x (vec2 u y) * A x (one z) -
        metricRicci g x (vec2 u z) * A x (one y)) +
      1/(4*τ) * (g.inner x u y * A x (one z) - g.inner x u z * A x (one y)) := by
  rw [← d1_eq,skew_d g _ _ x h,hb,hb]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Harnack.Jets
end AncientKRF
