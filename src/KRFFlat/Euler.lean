import KRFFlat.Chart

/-! # Radial and constant fields in a local chart, with their Lie bracket. -/
noncomputable section
open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial
namespace AncientKRF.Flat
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

open VectorField

abbrev localFrame (e : PartialDiffeomorph I 𝓘(ℝ,E) M E 1) (u : E) :=
  mpullback I 𝓘(ℝ,E) e (fun _ => u)
abbrev euler (e : PartialDiffeomorph I 𝓘(ℝ,E) M E 1) :=
  mpullback I 𝓘(ℝ,E) e (fun x => x)

variable {e : PartialDiffeomorph I 𝓘(ℝ,E) M E 1} {x : M}

omit [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M] in
theorem chart_deriv_inv (hx : x ∈ e.source) :
    (mfderiv I 𝓘(ℝ,E) e x).IsInvertible :=
  (e.isLocalDiffeomorphAt _ _ _ hx).isInvertible_mfderiv one_ne_zero

omit [I.Boundaryless] in
theorem frame_smooth (hx : x ∈ e.source) (h : ContMDiffAt I 𝓘(ℝ,E) ∞ e x) (u : E) :
    ContMDiffAt I I.tangent ∞ (T% (localFrame e u)) x := by
  let Y : (z : E) → TangentSpace 𝓘(ℝ,E) z := fun _ => u
  have hu : ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞
      (T% Y) (e x) := contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact hu.mpullback_vectorField_preimage h (chart_deriv_inv hx) (by simp)

omit [I.Boundaryless] in
theorem euler_smooth (hx : x ∈ e.source) (h : ContMDiffAt I 𝓘(ℝ,E) ∞ e x) :
    ContMDiffAt I I.tangent ∞ (T% (euler e)) x := by
  let Y : (z : E) → TangentSpace 𝓘(ℝ,E) z := fun z => z
  have hu : ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞
      (T% Y) (e x) := contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_id
  exact hu.mpullback_vectorField_preimage h (chart_deriv_inv hx) (by simp)

omit [I.Boundaryless] in
theorem euler_bracket (h : ContMDiffAt I 𝓘(ℝ,E) ∞ e x) (u : E) :
    mlieBracket I (euler e) (localFrame e u) x = -localFrame e u x := by
  let R : (z : E) → TangentSpace 𝓘(ℝ,E) z := fun z => z
  let Y : (z : E) → TangentSpace 𝓘(ℝ,E) z := fun _ => u
  have hr : ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (T% R) (e x) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_id
  have hy : ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (T% Y) (e x) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  have eq : mlieBracket 𝓘(ℝ,E) R Y = -Y := by
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    funext z
    change lieBracketWithin ℝ id (fun _ : E => u) univ z = -u
    simp [lieBracketWithin]
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have : IsManifold 𝓘(ℝ,E) (minSmoothness ℝ 2) E := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have b := mpullback_mlieBracket (V := R) (W := Y) (hr.mdifferentiableAt (by simp))
    (hy.mdifferentiableAt (by simp)) h (by simp [minSmoothness_of_isRCLikeNormedField])
  rw [eq, mpullback_apply, Pi.neg_apply, map_neg] at b
  exact b.symm

end AncientKRF.Flat
