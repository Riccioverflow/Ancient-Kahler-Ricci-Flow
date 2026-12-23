import KRFJets.Product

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
abbrev one {x : M} (w : TangentSpace I x) := fun _ : Fin 1 => w

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem lap_sum (g : SmoothRiemannianMetric I M) (A : TF s) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (v : Fin s → TangentSpace I x) :
    lap g A x v = ∑ i, d2 g A x (Fin.cons (e i) (Fin.cons (e i) v)) := by
  rw [lap,roughLap0STensor_apply,metricTraceFirstTwo0SAt_eq_sum_basis g e _
    (metricInverseInBasis_of_orthonormal g e he)]
  simp only [metricTrace0S2InBasis,identityInvMetric,diagonalInvMetric,ite_mul,one_mul,
    zero_mul,Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem lap_add (g : SmoothRiemannianMetric I M) (A B : TF s) (x : M)
    (v : Fin s → TangentSpace I x) :
    lap g (A+B) x v = lap g A x v + lap g B x v := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis g x
  rw [lap_sum g _ x e he,lap_sum g A x e he,lap_sum g B x e he,d2_add,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => rfl

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem lap_smul (g : SmoothRiemannianMetric I M) (r : ℝ) (A : TF s) (x : M)
    (v : Fin s → TangentSpace I x) :
    lap g (r • A) x v = r * lap g A x v := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis g x
  rw [lap_sum g _ x e he,lap_sum g A x e he,d2_smul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem lap_product (g : SmoothRiemannianMetric I M) (A B : TF 1) (x : M)
    (h : d1 g A x = 0 ∨ d1 g B x = 0) (y z : TangentSpace I x) :
    lap g (tensor0SFieldProduct ∞ A B) x (vec2 y z) =
      lap g A x (one y) * B x (one z) + A x (one y) * lap g B x (one z) := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis g x
  have eq : vec2 y z = Fin.append (one y) (one z) := by funext i; fin_cases i <;> rfl
  rw [lap_sum g _ x e he,lap_sum g A x e he,lap_sum g B x e he,d2_product,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [tensor0SProductNabla2_apply]
  rcases h with h|h <;> simp only [h,Tensor0SSpace.zero_apply,zero_mul,mul_zero,add_zero]

end Harnack.Jets
end AncientKRF
