import KRFJets.Laplacian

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

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem prod_apply (A B : TF 1) (x : M) (y z : TangentSpace I x) :
    tensor0SFieldProduct ∞ A B x (vec2 y z) = A x (one y) * B x (one z) := by
  rw [tensor0SField_product_apply]
  have h1 : vec2 y z ∘ Fin.castAdd 1 = one y := by funext i; fin_cases i; rfl
  have h2 : vec2 y z ∘ Fin.natAdd 1 = one z := by funext i; fin_cases i; rfl
  rw [h1,h2]

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem dprod_apply (g : SmoothRiemannianMetric I M) (A B : TF 1) (x : M)
    (u y z : TangentSpace I x) :
    d1 g (tensor0SFieldProduct ∞ A B) x (vec3 u y z) =
      d1 g A x (vec2 u y) * B x (one z) + A x (one y) * d1 g B x (vec2 u z) := by
  have h : vec3 u y z = Fin.cons u (Fin.append (one y) (one z)) := by
    funext i; fin_cases i <;> rfl
  have j (v : TangentSpace I x) : vec2 u v = Fin.cons u (one v) := by
    funext i; fin_cases i <;> rfl
  rw [d1_product,h,j,j,tensor0SProductNabla_apply]

def skewField (A B : TF 1) : TF 2 :=
  (1/2:ℝ) • tensor0SFieldProduct ∞ A B + (-(1/2):ℝ) • tensor0SFieldProduct ∞ B A

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem skew_eval (A B : TF 1) (x : M) (y z : TangentSpace I x) :
    skewField A B x (vec2 y z) =
      (A x (one y) * B x (one z) - B x (one y) * A x (one z))/2 := by
  change 1/2 * tensor0SFieldProduct ∞ A B x (vec2 y z) +
    -(1/2) * tensor0SFieldProduct ∞ B A x (vec2 y z) = _
  rw [prod_apply,prod_apply]; ring

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem skew_d (g : SmoothRiemannianMetric I M) (A B : TF 1) (x : M)
    (h : d1 g A x = 0) (u y z : TangentSpace I x) :
    d1 g (skewField A B) x (vec3 u y z) =
      (A x (one y) * d1 g B x (vec2 u z) - d1 g B x (vec2 u y) * A x (one z))/2 := by
  rw [skewField,d1_add,d1_smul,d1_smul]
  change 1/2 * d1 g (tensor0SFieldProduct ∞ A B) x (vec3 u y z) +
    -(1/2) * d1 g (tensor0SFieldProduct ∞ B A) x (vec3 u y z) = _
  rw [dprod_apply,dprod_apply,h,Tensor0SSpace.zero_apply,Tensor0SSpace.zero_apply]; ring

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem skew_lap (g : SmoothRiemannianMetric I M) (A B : TF 1) (x : M)
    (h : d1 g A x = 0) (y z : TangentSpace I x) :
    lap g (skewField A B) x (vec2 y z) =
      (lap g A x (one y) * B x (one z) + A x (one y) * lap g B x (one z) -
        (lap g B x (one y) * A x (one z) + B x (one y) * lap g A x (one z)))/2 := by
  rw [skewField,lap_add,lap_smul,lap_smul,lap_product g A B x (.inl h),
    lap_product g B A x (.inr h)]
  ring

end Harnack.Jets
end AncientKRF
