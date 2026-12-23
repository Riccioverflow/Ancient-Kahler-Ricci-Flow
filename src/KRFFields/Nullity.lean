import KRFFields.Field
import KRFSplitting.RicciNull

/-! # The curvature and Ricci endomorphisms annihilate a parallel field. -/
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
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M} {X : SmoothField I M}

open DifferentialGeometry.Geometry.Curvature
variable [BoundarylessManifold I M]

omit [I.Boundaryless] in
theorem ParallelField.curvature (p : ParallelField g X) (x : M)
    (u v : TangentSpace I x) : riemannOp (leviCivitaConnection g) x u v (X x) = 0 := by
  let D := leviCivitaConnection g
  have : CovariantDerivative.ContMDiffCovariantDerivative D ∞ :=
    leviCivitaConnection_contMDiffCovariantDerivative g
  obtain ⟨U,rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x u
  obtain ⟨V,rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x v
  have zero (Y : ∀ y : M, TangentSpace I y) : covApply D Y X = 0 :=
    funext fun y => p y (Y y)
  change riemannOp D x (U x) (V x) (X x) = _
  rw [riemannOp_apply_smooth D U.contMDiff V.contMDiff X.contMDiff, riemannSec_def,
    zero, zero, D.zero]
  simp [D, p x]

theorem ParallelField.ricci_null (p : ParallelField g X) (h : IsKahler g J)
    (x : M) (hb : BKAt g J x) : ricciTensor g x (X x) (X x) = 0 := by
  apply (h.ricci_null_iff x hb (X x)).mpr
  intro u v w
  rw [(h.identities x).pair, paperRm, eq_inner_riem, p.curvature, map_zero, neg_zero]

end AncientKRF
