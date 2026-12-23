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

open DifferentialGeometry.Geometry.Metric.Family

def value (S : SolutionFamily (I := I) (M := M)) (a : ℝ)
    (A B : ℝ → TF 1) (r : ℝ) (y : M) : ℝ :=
  let U := skewField (A r) (B r)
  inner0S (S.metric r) y 4 (Tensor0SField.domDomCongr ∞ curvatureSlotSwap (S.rm04 r) y)
      ((U y).product (U y)) +
    2 * inner0S (S.metric r) y 3 (hamiltonPField (S.metric r) y)
      ((U y).product (A r y)) +
    inner0S (S.metric r) y 2 (hamiltonMOriginField a r (S.metric r) y)
      ((A r y).product (A r y))

def heat (S : SolutionFamily (I := I) (M := M)) (t : ℝ) (x : M)
    (f : ℝ → M → ℝ) : ℝ :=
  deriv (fun r => f r x) t - Family.laplacianAt (flowG S) t (f t) x

def Evolves (S : SolutionFamily (I := I) (M := M)) (t : ℝ) (x : M)
    (f : ℝ → M → ℝ) (c : ℝ) : Prop :=
  HasDerivAt (fun r => f r x) (deriv (fun r => f r x) t) t ∧ heat S t x f = c

set_option maxHeartbeats 450000 in
omit [BoundarylessManifold I M] in
theorem Adapted.equation {D : RealTimeInterval}
    (hs : IsSolutionOn S D) (q : HarnackClock) (ht : q.time ∈ D.regular)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, (S.metric q.time).inner x (e i) (e j) = if i = j then 1 else 0)
    {w v : TangentSpace I x} {A B : ℝ → TF 1}
    (k : Adapted (S.metric q.time) x q.time q.elapsed w v A B) :
    Evolves S q.time x (value S q.origin A B) (reactionAt S q x e w v) := by
  let U (r : ℝ) := skewField (A r) (B r)
  have d := hamilton_harnack_block_exact_evolution_of_tensor_test_jet S hs q ht x e he U A
    (by intro y z; simp only [U,tup2]; apply skew_swap) ((d1_eq _ _ _).symm.trans k.flat)
    (by intro u y z; rw [tup3,tup2,tup2]; exact skew_jacobi _ _ _ x q.elapsed k.flat k.bend u y z)
    (moving_skew _ A B x q.time _ k.moveA k.moveB k.flat) k.moveA
  refine ⟨d.1,d.2.trans ?_⟩
  simp only [U,skew_eval,k.left,k.right,reactionAt]
  rfl

end Harnack.Jets
end AncientKRF
