import KRFFields.Field
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.Torsion

/-! # Holomorphicity of a parallel field is independent of the Kähler metric. -/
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
  {g g' : SmoothRiemannianMetric I M} {J : TangentJ I M} {X : SmoothField I M}

def IsKahler.rotate (h : IsKahler g J) (X : SmoothField I M) : SmoothField I M :=
  ⟨fun y => J y (X y), h.smooth X X.contMDiff⟩

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
theorem IsKahler.rotate_parallel (h : IsKahler g J) (hp : ParallelField g X) :
    ParallelField g (h.rotate X) := by
  intro x v
  exact (h.parallel X X.contMDiff x v).trans (by rw [hp x v, map_zero])

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
theorem swap_derivative (g g' : SmoothRiemannianMetric I M)
    (X Y : SmoothField I M) (x : M) :
    leviCivitaConnection g' X x (Y x) - leviCivitaConnection g X x (Y x) =
    leviCivitaConnection g' Y x (X x) - leviCivitaConnection g Y x (X x) := by
  have eq (k : SmoothRiemannianMetric I M) :=
    torsion_free_apply (leviCivitaConnection_isTorsionFree k) (x := x)
      (X := Y) (Y := X) (Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (X.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  exact sub_eq_sub_iff_sub_eq_sub.mp ((eq g').trans (eq g).symm)

omit [CompleteSpace E] [I.Boundaryless] in
theorem ParallelField.complex_linear (hp : ParallelField g X)
    (h : IsKahler g J) (h' : IsKahler g' J) (x : M) (v : TangentSpace I x) :
    leviCivitaConnection g' X x (J x v) = J x (leviCivitaConnection g' X x v) := by
  obtain ⟨Y,rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x v
  have s (Z : SmoothField I M) := swap_derivative g g' X Z x
  have e := s (h.rotate Y)
  have d := s Y
  rw [hp, sub_zero] at e d
  change leviCivitaConnection g' X x (J x (Y x)) =
    leviCivitaConnection g' (fun y => J y (Y y)) x (X x) -
    leviCivitaConnection g (fun y => J y (Y y)) x (X x) at e
  rw [e, d, h'.parallel Y Y.contMDiff, h.parallel Y Y.contMDiff, map_sub]

omit [CompleteSpace E] [I.Boundaryless] in
theorem ParallelField.of_killing_pair (hp : ParallelField g X)
    (h : IsKahler g J) (h' : IsKahler g' J)
    (k : KillingField g' X) (l : KillingField g' (h.rotate X)) : ParallelField g' X := by
  intro x v
  let w := leviCivitaConnection g' X x v
  have a := k x v w
  have b := l x v (J x w)
  change g'.inner x (leviCivitaConnection g' (fun y => J y (X y)) x v) (J x w) +
    g'.inner x v (leviCivitaConnection g' (fun y => J y (X y)) x (J x w)) = 0 at b
  rw [h'.parallel X X.contMDiff, h'.parallel X X.contMDiff, h'.orthogonal,
    hp.complex_linear h h', h'.square, map_neg] at b
  by_contra hn
  have p := g'.pos x w hn
  dsimp only [w] at *
  linarith only [p, a, b]

end AncientKRF
