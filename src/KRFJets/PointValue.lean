import KRFJets.Tuples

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

def alt (A B : TF 1) (x : M) := HamiltonHarnackTwoForm.ofTensor0S
  (skewField A B x) (by intro y z; rw [tup2,tup2,skew_swap])

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem alt_tensor (A B : TF 1) (x : M) :
    (alt A B x).toTensor0S (I := I) = skewField A B x :=
  HamiltonHarnackTwoForm.toTensor0S_ofTensor0S _ _

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem alt_apply (A B : TF 1) (x : M) (y z : TangentSpace I x) :
    alt A B x ![y,z] =
      (A x (one y) * B x (one z) - B x (one y) * A x (one z))/2 := by
  change (alt A B x).toTensor0S (I := I) ![y,z] = _
  rw [alt_tensor,tup2,skew_eval]

theorem point_quadratic (q : HarnackClock) (h : IsKahler (S.metric q.time) J)
    (A B : TF 1) (x : M) (w v : TangentSpace I x)
    (ha : ∀ y, A x (one y) = (S.metric q.time).inner x w y)
    (hb : ∀ y, B x (one y) = (S.metric q.time).inner x v y) :
    hamiltonHarnackQuadraticAt S q x (alt A B x) (A x) = (blocks S q h x).test w v := by
  let g := S.metric q.time
  obtain ⟨e,he⟩ := exists_orthonormal_basis g x
  rw [hamiltonHarnackQuadraticAt_eq_hamiltonBlockQuadratic _ _ _ _ _ e
    (metricInverseInBasis_identity_of_orthonormal g e he)]
  refine Eq.trans ?_ ((blocks S q h x).quadratic (frame_represents g x e he w)
    (frame_represents g x e he v))
  have ek (a b c d : TangentSpace I x) :
      kForm g x a b c d = tensor04StandardAt (S.rm04 q.time x) a b d c := by
    rw [kForm_eval,paperRm]
    have m := mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
    have hh : metricRm04StandardAt g x a b d c = -metricRm04StandardAt g x a b c d :=
      m.anti_last _ _ _ _
    rw [← hh]
    simp only [metricRm04StandardAt,SolutionFamily.rm04,metricRm04_apply,g]
  dsimp only [g] at ek ⊢
  simp only [blocks,ek,pForm_eval,mForm_eval,alt_apply,tup3]
  simp only [tup2]
  simp only [tup1,ha,hb]
  rfl

end Harnack.Jets
end AncientKRF
