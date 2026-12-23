import KRFJets.Preservation
import DifferentialGeometry.Geometry.Bundle.FrameBasis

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

/-- Continuity against continuous families of linear functionals, tested on
smooth sections. This formulation avoids choosing a frame for every tensor. -/
def Slot (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (z : P) (b : P → M)
    (u : ∀ q, TangentSpace I (b q)) : Prop :=
  ∀ L : ∀ q, TangentSpace I (b q) →ₗ[ℝ] ℝ,
    (∀ V : VF I M, ContinuousAt (fun q => L q (V (b q))) z) →
    ContinuousAt (fun q => L q (u q)) z

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M]
  [FiniteDimensional ℝ E] in
theorem Slot.smul {u : ∀ q, TangentSpace I (b q)} (hu : Slot I z b u)
    {r : P → ℝ} (hr : ContinuousAt r z) :
    Slot I z b (fun q => r q • u q) := by
  intro L h
  simp only [map_smul,smul_eq_mul]
  exact hr.mul (hu L h)

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem Slot.rotate {u : ∀ q, TangentSpace I (b q)} (hu : Slot I z b u)
    (h : IsKahler g J) : Slot I z b (fun q => J (b q) (u q)) := by
  intro L hh
  apply hu (fun q => (L q).comp (J (b q)))
  intro V
  exact hh (turn h V)

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem slot_const (z : P) (x : M) (w : TangentSpace I x) :
    Slot I z (fun _ => x) (fun _ => w) := by
  obtain ⟨V,hV⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x w
  subst w
  exact fun _ h => h V

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M]
  [FiniteDimensional ℝ E] in
theorem Slot.eval {u : ∀ q, TangentSpace I (b q)} (hu : Slot I z b u)
    (f : ∀ q, TangentSpace I (b q) → ℝ)
    (ha : ∀ q v w, f q (v+w) = f q v + f q w)
    (hs : ∀ q (r : ℝ) v, f q (r • v) = r * f q v)
    (hc : ∀ V : VF I M, ContinuousAt (fun q => f q (V (b q))) z) :
    ContinuousAt (fun q => f q (u q)) z :=
  hu (fun q => { toFun := f q, map_add' := ha q, map_smul' := hs q }) hc

end Harnack.Local
end AncientKRF
