import KRFExperiment.Geometry

/-! # Smooth parallel and Killing fields. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
namespace AncientKRF
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

abbrev SmoothField (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] := Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

def ParallelField (g : SmoothRiemannianMetric I M) (X : SmoothField I M) : Prop :=
  ∀ x, ∀ v : TangentSpace I x, leviCivitaConnection g X x v = 0

def KillingField (g : SmoothRiemannianMetric I M) (X : SmoothField I M) : Prop :=
  ∀ x, ∀ v w : TangentSpace I x, g.inner x (leviCivitaConnection g X x v) w +
    g.inner x v (leviCivitaConnection g X x w) = 0

end AncientKRF
