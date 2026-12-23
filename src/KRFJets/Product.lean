import KRFJets.Basic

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

variable {s : ℕ}

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem d1_add (g : SmoothRiemannianMetric I M) (A B : TF s) :
    d1 g (A+B) = d1 g A + d1 g B :=
  unique (derivs g (A+B)).first ((derivs g A).first.add (derivs g B).first)

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem d1_smul (g : SmoothRiemannianMetric I M) (c : ℝ) (A : TF s) :
    d1 g (c • A) = c • d1 g A :=
  unique (derivs g (c • A)).first ((derivs g A).first.smul c)

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem d2_add (g : SmoothRiemannianMetric I M) (A B : TF s) :
    d2 g (A+B) = d2 g A + d2 g B := by
  rw [d2_eq,d2_eq,d2_eq,d1_add,d1_add]

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem d2_smul (g : SmoothRiemannianMetric I M) (c : ℝ) (A : TF s) :
    d2 g (c • A) = c • d2 g A := by
  rw [d2_eq,d2_eq,d1_smul,d1_smul]

variable {p q : ℕ}

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem d1_product (g : SmoothRiemannianMetric I M) (A : TF p) (B : TF q) :
    d1 g (tensor0SFieldProduct ∞ A B) = tensor0SProductNabla A (d1 g A) B (d1 g B) :=
  unique (derivs g _).first (tensor0SProductNabla_realizes (metricCov g)
    A (d1 g A) B (d1 g B) (derivs g A).first (derivs g B).first)

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem d2_product (g : SmoothRiemannianMetric I M) (A : TF p) (B : TF q) :
    d2 g (tensor0SFieldProduct ∞ A B) =
      tensor0SProductNabla2 A (d1 g A) (d2 g A) B (d1 g B) (d2 g B) := by
  rw [d2_eq,d1_product]
  exact unique (derivs g _).first (tensor0SProductNabla2_realizes (metricCov g)
    A (d1 g A) (d2 g A) B (d1 g B) (d2 g B)
    (derivs g A).first (derivs g A).second (derivs g B).first (derivs g B).second)

end Harnack.Jets
end AncientKRF
