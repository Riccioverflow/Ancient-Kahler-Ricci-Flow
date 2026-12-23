import KRFHarnack.Tensors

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

namespace Harnack
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable (S : SolutionFamily (I := I) (M := M)) (q : HarnackClock)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem kahler_skew (h : IsKahler g J) (x : M) (a b : TangentSpace I x) :
    g.inner x (J x a) b = -g.inner x a (J x b) := by
  have k := h.orthogonal x a (J x b)
  rw [h.square, map_neg] at k
  exact neg_eq_iff_eq_neg.mp k

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem frame_skew (h : IsKahler g J) (x : M)
    (e : Module.Basis ι ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    SkewFrame e (J x) := by
  intro f l
  have expand (z : TangentSpace I x) (k : TangentSpace I x →ₗ[ℝ] ℝ) :
      k z = ∑ i, g.inner x z (e i) * k (e i) := by
    have t := congrArg k (e.sum_repr z)
    simp only [map_sum,map_smul,smul_eq_mul,Metric.basis_repr_eq_inner_of_orthonormal g e he] at t
    exact t.symm
  simp only [expand (J x _) f,expand (J x _) l,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [kahler_skew h x (e j), g.symm x (e j)]
  ring

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem frame_represents (g : SmoothRiemannianMetric I M) (x : M)
    (e : Module.Basis ι ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (w : TangentSpace I x) : Represents e (fun i => g.inner x w (e i)) w := by
  simpa only [Represents, Metric.basis_repr_eq_inner_of_orthonormal g e he] using e.sum_repr w

end Harnack
end AncientKRF
