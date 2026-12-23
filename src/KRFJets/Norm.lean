import KRFJets.Apply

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

open DifferentialGeometry.Geometry.Metric.Family

def lengthSq (S : SolutionFamily (I := I) (M := M)) (A : ℝ → TF 1) (r : ℝ) (x : M) :=
  inner0S (S.metric r) x 1 (A r x) (A r x)

def energy (g : SmoothRiemannianMetric I M) (A : TF 1) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) : ℝ :=
  ∑ i, inner0S g x 1 (tensor0SCurry 1 x (d1 g A x) (e i))
    (tensor0SCurry 1 x (d1 g A x) (e i))

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem fixed_speed (S : SolutionFamily (I := I) (M := M)) (q : HarnackClock)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, (S.metric q.time).inner x (e i) (e j) = if i = j then 1 else 0)
    (A : ℝ → TF 1) (c : ℝ) :
    speed (S.metric q.time) (A q.time) x c -
        metricTrace0S2TensorInBasis e identityInvMetric (hamiltonTestWNabla2Field S q A x) +
      covariantEndomorphismAction0S (A q.time x) (hamiltonTestRicciEndAt S q x) =
      c • A q.time x := by
  have tr : metricTrace0S2TensorInBasis e identityInvMetric (hamiltonTestWNabla2Field S q A x) =
      lap (S.metric q.time) (A q.time) x := by
    apply tensor0SSpace_ext
    intro v
    rw [metricTrace0S2TensorInBasis_apply,lap,roughLap0STensor_apply,
      metricTraceFirstTwo0SAt_eq_sum_basis _ e _ (metricInverseInBasis_of_orthonormal _ e he)]
    rfl
  rw [tr]
  change lap (S.metric q.time) (A q.time) x + c • A q.time x -
      act (S.metric q.time) (A q.time) x - lap (S.metric q.time) (A q.time) x +
      act (S.metric q.time) (A q.time) x = _
  abel

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem Moves.norm {D : RealTimeInterval} (hs : IsSolutionOn S D) (q : HarnackClock)
    (ht : q.time ∈ D.regular) (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, (S.metric q.time).inner x (e i) (e j) = if i = j then 1 else 0)
    {A : ℝ → TF 1} {c : ℝ} (ha : Moves (S.metric q.time) A x q.time c) :
    Evolves S q.time x (lengthSq S A)
      (2 * c * lengthSq S A q.time x - 2 * energy (S.metric q.time) (A q.time) x e) := by
  let d := speed (S.metric q.time) (A q.time) x c
  have f := hamiltonTestWNablaField_realizes S q A
  have g := hamiltonTestWNabla2Field_realizes S q A
  obtain ⟨htm,h⟩ := inner0S_time_deriv_sub_laplacianAt_eq_fixed_metric_orthonormal
    (G := flowG S) (t := q.time) (x := x) (hamiltonTestRicciAt S q x)
    (hamiltonTestRicciEndAt S q x)
    A (hamiltonTestWNablaField S q A) (hamiltonTestWNabla2Field S q A)
    A (hamiltonTestWNablaField S q A) (hamiltonTestWNabla2Field S q A)
    d d (hamiltonTestRicciAt_symm S q x) (hamiltonTestRicciEndAt_inner S q x)
    (flowMetric_inner_hasDerivAt S hs q ht x) ha ha f g f g
    (flowG_connection_smooth S q.time) e he
  refine ⟨htm.differentiableAt.hasDerivAt,?_⟩
  unfold heat lengthSq
  dsimp only [d] at h
  rw [fixed_speed S q x e he A c,inner0S_smul_left,inner0S_smul_right] at h
  refine (congrArg (fun a => a - _) htm.deriv).trans (h.trans ?_)
  change c * lengthSq S A q.time x + c * lengthSq S A q.time x -
      2 * energy (S.metric q.time) (A q.time) x e = 2*c*lengthSq S A q.time x - _
  ring

end Harnack.Jets
end AncientKRF
