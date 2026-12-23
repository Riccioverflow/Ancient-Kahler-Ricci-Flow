import KRFJets.Wedge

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

abbrev act {s : ℕ} (g : SmoothRiemannianMetric I M) (A : TF s) (x : M) :=
  covariantEndomorphismAction0S (A x) (ricciEndAt g (metricRicci g x)).toContinuousLinearMap

abbrev speed (g : SmoothRiemannianMetric I M) (A : TF 1) (x : M) (c : ℝ) :=
  lap g A x + c • A x - act g A x

def Moves (g : SmoothRiemannianMetric I M) (A : ℝ → TF 1) (x : M) (t c : ℝ) :=
  ∀ v : Fin 1 → TangentSpace I x, HasDerivAt (fun r => A r x v) (speed g (A t) x c v) t

omit [I.Boundaryless] in
theorem act_one (g : SmoothRiemannianMetric I M) (A : TF 1) (x : M)
    (y : TangentSpace I x) :
    act g A x (one y) = A x (one (ricEndoRaisedFib g x y)) := by
  rw [act,covariantEndomorphismAction0S_apply,Fin.sum_univ_one,metricRicci_apply]
  congr 1
  funext i
  fin_cases i
  exact ricciEnd_eq_raised g x y

omit [I.Boundaryless] in
theorem act_two (g : SmoothRiemannianMetric I M) (A : TF 2) (x : M)
    (y z : TangentSpace I x) :
    act g A x (vec2 y z) = A x (vec2 (ricEndoRaisedFib g x y) z) +
      A x (vec2 y (ricEndoRaisedFib g x z)) := by
  rw [act,covariantEndomorphismAction0S_apply,Fin.sum_univ_two,metricRicci_apply]
  congr 2
  · funext i
    fin_cases i
    · exact ricciEnd_eq_raised g x y
    · rw [Function.update_of_ne (by decide)]; rfl
  · funext i
    fin_cases i
    · rw [Function.update_of_ne (by decide)]; rfl
    · exact ricciEnd_eq_raised g x z

omit [I.Boundaryless] in
theorem speed_one (g : SmoothRiemannianMetric I M) (A : TF 1) (x : M) (c : ℝ)
    (y : TangentSpace I x) :
    speed g A x c (one y) = lap g A x (one y) + c * A x (one y) -
      A x (one (ricEndoRaisedFib g x y)) := by
  rw [← act_one]
  rfl

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem zero_of_one {x : M} {A : Tensor0SSpace 2 I x}
    (h : ∀ y z, A (vec2 y z) = 0) : A = 0 := by
  apply tensor0SSpace_ext
  intro v
  have e : v = vec2 (v 0) (v 1) := by funext i; fin_cases i <;> rfl
  rw [e,h,Tensor0SSpace.zero_apply]

end Harnack.Jets
end AncientKRF
