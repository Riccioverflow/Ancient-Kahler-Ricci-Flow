import KRFFlat.Euler

/-! # The radial derivative equation for the angular derivatives of a null section. -/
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

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
variable [FiniteDimensional ℝ E] [T2Space M] {x : M}
  {g : SmoothRiemannianMetric I M}

omit [I.Boundaryless] [CompleteSpace E] in
theorem localize {X : ∀ y : M, TangentSpace I y}
    (s : ∀ᶠ y in 𝓝 x, ContMDiffAt I I.tangent ∞ (T% X) y) :
    ∃ Y : SmoothField I M, ∀ᶠ y in 𝓝 x, Y y = X y := by
  let U := {y : M | ContMDiffAt I I.tangent ∞ (T% X) y}
  have sm : ContMDiffOn I I.tangent ∞ (T% X) U :=
    fun _ h => ContMDiffAt.contMDiffWithinAt h
  obtain ⟨_,_,S,_,_,e⟩ := exists_smoothBumpFunction_contMDiffSection_eq_smul
    (I := I) (p := x) (F := E) (V := (TangentSpace I : M → Type _))
    (fun _ : Unit => U) (fun _ => s) (fun _ => X) (fun _ => sm)
  exact ⟨S (), e.mono fun _ h => h ()⟩

def energy (g : SmoothRiemannianMetric I M) (X : SmoothField I M)
    (Y : ∀ y : M, TangentSpace I y) (y : M) : ℝ :=
  let v := leviCivitaConnection g X y (Y y)
  g.inner y v v

omit [CompleteSpace E] [T2Space M] [I.Boundaryless] in
theorem smooth_energy (g : SmoothRiemannianMetric I M) (X Y : SmoothField I M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (energy g X Y) := by
  have d := covApply_contMDiff (leviCivitaConnection g) Y.contMDiff X.contMDiff
  intro y
  exact (contMDiffAt_totalSpace_iff.mp
    (g.contMDiff.contMDiffAt.clm_bundle_apply₂ (d y) (d y))).2

variable [BoundarylessManifold I M]
omit [I.Boundaryless] in
theorem energy_radial_global (X R Y : SmoothField I M)
    (hv : ∀ᶠ y in 𝓝 x, leviCivitaConnection g X y (R y) = 0)
    (hb : VectorField.mlieBracket I R Y x = -Y x)
    (hc : riemannOp (leviCivitaConnection g) x (R x) (Y x) (X x) = 0) :
    mfderiv I 𝓘(ℝ, ℝ) (energy g X Y) x (R x) = (-2 : ℝ) * energy g X Y x := by
  let D := leviCivitaConnection g
  have hs : CovariantDerivative.ContMDiffCovariantDerivative D ∞ :=
    leviCivitaConnection_contMDiffCovariantDerivative g
  let V := covApply D Y X
  have vz : D (covApply D R X) x = 0 := by
    have eq := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (σ := covApply D R X) (σ' := 0) (x := x)
      ((covApply_contMDiff D R.contMDiff X.contMDiff).mdifferentiableAt (by simp))
      (mdifferentiableAt_zeroSection (𝕜 := ℝ) (F := E) (E := TangentSpace I) (IB := I))
      univ_mem hv
    rw [eq, D.zero]
    rfl
  have dv : D V x (R x) = -V x := by
    change riemannOp D x (R x) (Y x) (X x) = 0 at hc
    rw [riemannOp_apply_smooth D R.contMDiff Y.contMDiff X.contMDiff,
      riemannSec_def, hb, vz, map_neg, zero_apply, sub_zero] at hc
    exact sub_eq_zero.mp hc
  have md := (covApply_contMDiff D Y.contMDiff X.contMDiff).mdifferentiableAt
    (x := x) (by simp)
  change mfderiv I 𝓘(ℝ,ℝ) (fun y => g.inner y (V y) (V y)) x (R x) =
    -2 * g.inner x (V x) (V x)
  rw [leviCivitaConnection_isMetricCompatible g (Y := V) (Z := V) md md
    (mem_univ x) (R x)]
  change g.inner x (D V x (R x)) (V x) + g.inner x (V x) (D V x (R x)) = _
  rw [dv, map_neg, map_neg]
  change -g.inner x (V x) (V x) + -g.inner x (V x) (V x) = (-2 : ℝ) * g.inner x (V x) (V x)
  ring

end AncientKRF.Flat
