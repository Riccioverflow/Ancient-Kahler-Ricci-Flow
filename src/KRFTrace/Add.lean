import KRFAncient.Peak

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

namespace Harnack.Rigidity
open ContinuousLinearMap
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
open Set Filter Jets DifferentialGeometry.Analysis.Calculus
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t τ : ℝ} {x : M} {w u v : TangentSpace I x}

omit [I.Boundaryless] in
theorem adapted_add {A B A' : ℝ → TF 1} (k : Adapted g x t τ w v A B)
    (k' : Adapted g x t τ u v A' B) :
    Adapted g x t τ (w+u) v (fun r => A r + A' r) B := by
  refine ⟨?_, k.right, ?_, k.bend, ?_, k.moveB⟩
  · intro y
    change A t x (one y) + A' t x (one y) = _
    rw [k.left,k'.left,map_add,add_apply]
  · rw [d1_add]
    change d1 g (A t) x + d1 g (A' t) x = _
    rw [k.flat,k'.flat,zero_add]
  · intro z
    have ez : z = one (z 0) := by funext i; fin_cases i; rfl
    rw [ez]
    have b := (k.moveA (one (z 0))).add (k'.moveA (one (z 0)))
    have q : speed g (A t + A' t) x (1 / τ) (one (z 0)) =
        speed g (A t) x (1 / τ) (one (z 0)) +
        speed g (A' t) x (1 / τ) (one (z 0)) := by
      rw [speed_one,speed_one,speed_one,lap_add]
      change _ + 1 / τ * (A t x (one (z 0)) + A' t x (one (z 0))) -
        (A t x (one (ricEndoRaisedFib g x (z 0))) +
          A' t x (one (ricEndoRaisedFib g x (z 0)))) = _
      ring
    rw [q]
    exact b

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem rot_add {A A' C C' : ℝ → TF 1} (hr : ∀ r, Rot J (A r) (C r)) (hr' : ∀ r, Rot J (A' r) (C' r)) :
    ∀ r, Rot J (A r + A' r) (C r + C' r) := by
  intro r y z
  change C r y (one z) + C' r y (one z) =
    -(A r y (one (J y z)) + A' r y (one (J y z)))
  rw [hr r,hr' r,neg_add]

theorem common (h : IsKahler g J) (x : M) (t τ : ℝ) (v : TangentSpace I x)
    {ι : Type*} (e : ι → TangentSpace I x) :
    ∃ (A C : ι → ℝ → TF 1) (B : ℝ → TF 1),
      (∀ i, Adapted g x t τ (e i) v (A i) B) ∧ (∀ i r, Rot J (A i r) (C i r)) := by
  obtain ⟨_,B,_,k,_⟩ := paired_jets h x t τ v v
  choose A B' C p _ hr using fun i => paired_jets h x t τ (e i) v
  exact ⟨A,C,B,fun i => ⟨(p i).left,k.right,(p i).flat,k.bend,(p i).moveA,k.moveB⟩,hr⟩


end Harnack.Rigidity
end AncientKRF
