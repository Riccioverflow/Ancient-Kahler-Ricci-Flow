import KRFLocal.Slot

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

namespace Harnack.Local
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
open Set Filter Jets
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family
variable {P : Type*} [TopologicalSpace P] {z : P} {b : P → M} {τ : P → ℝ}

variable {u v w l : ∀ q, TangentSpace I (b q)}

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M]
  [FiniteDimensional ℝ E] in
theorem slot_two (hu : Slot I z b u) (hv : Slot I z b v)
    (F : ∀ q, Form (TangentSpace I (b q)))
    (h : ∀ U V : VF I M, ContinuousAt (fun q => F q (U (b q)) (V (b q))) z) :
    ContinuousAt (fun q => F q (u q) (v q)) z := by
  apply hu (fun q => (F q).flip (v q))
  intro U
  exact hv (fun q => F q (U (b q))) (h U)

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M]
  [FiniteDimensional ℝ E] in
theorem slot_three (hu : Slot I z b u) (hv : Slot I z b v) (hw : Slot I z b w)
    (F : ∀ q, Tri (TangentSpace I (b q)))
    (h : ∀ U V W : VF I M, ContinuousAt (fun q => F q (U (b q)) (V (b q)) (W (b q))) z) :
    ContinuousAt (fun q => F q (u q) (v q) (w q)) z := by
  apply hu.eval (fun q x => F q x (v q) (w q)) (by intros; simp) (by intros; simp)
  intro U
  exact slot_two hv hw (fun q => F q (U (b q))) (h U)

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M]
  [FiniteDimensional ℝ E] in
theorem slot_four (hu : Slot I z b u) (hv : Slot I z b v) (hw : Slot I z b w)
    (hl : Slot I z b l) (F : ∀ q, Four (TangentSpace I (b q)))
    (h : ∀ U V W X : VF I M,
      ContinuousAt (fun q => F q (U (b q)) (V (b q)) (W (b q)) (X (b q))) z) :
    ContinuousAt (fun q => F q (u q) (v q) (w q) (l q)) z := by
  apply hu.eval (fun q x => F q x (v q) (w q) (l q)) (by intros; simp) (by intros; simp)
  intro U
  exact slot_three hv hw hl (fun q => F q (U (b q))) (h U)

end Harnack.Local
end AncientKRF
