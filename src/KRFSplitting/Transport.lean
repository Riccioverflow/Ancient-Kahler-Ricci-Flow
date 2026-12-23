import KRFSplitting.Heat
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.TerminalKernel

/-! # Transport the kernel argument to the actual Levi-Civita connection. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 900000

open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open Set
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open CovariantDerivative

namespace RicciGauge
variable (G : RicciGauge S)

omit [CompleteSpace E] [I.Boundaryless] in
theorem push_kernel (t : ℝ) (x : M) (v : TangentSpace I x) :
    v ∈ (G.pulled t x).ker ↔ G.U t x v ∈ (ricciSharp (S.metric t) x).ker := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change G.pulled t x v = 0 ↔ ricciSharp (S.metric t) x (G.U t x v) = 0
  rw [← G.apply_pulled, map_eq_zero_iff _ (G.U t x).injective]

omit [CompleteSpace E] [I.Boundaryless] in
theorem kernel_invariant (t : ℝ)
    (hi : IsCovariantlyInvariantSubmoduleFamily (G.pullCov t) (fun y => (G.pulled t y).ker)) :
    IsCovariantlyInvariantSubmoduleFamily (leviCivitaConnection (S.metric t))
      (fun y => (ricciSharp (S.metric t) y).ker) := by
  intro Y O ho hy x hx v
  let W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun y => (G.U t y).symm (Y y), (G.smooth_slice_inv t).clm_bundle_apply Y.contMDiff⟩
  have hw (y : M) : G.U t y (W y) = Y y := (G.U t y).apply_symm_apply _
  have hmem (y : M) (hoy : y ∈ O) : W y ∈ (G.pulled t y).ker := by
    rw [G.push_kernel, hw]
    exact hy y hoy
  have hp := (G.push_kernel t x _).mp (hi W O ho hmem x hx v)
  have hcov : G.U t x ((G.pullCov t) W x v) =
      (leviCivitaConnection (S.metric t)) Y x v := by
    have hc := map_pullbackFiberwiseLinearEquiv_apply (fun y => (G.U t y).toLinearEquiv)
      ((G.smooth_slice t).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).clm_bundle_map
      (leviCivitaConnection (S.metric t)) W x v
    have hfun : (fun y => (G.U t y).toLinearEquiv (W y)) = ⇑Y := funext hw
    rw [hfun] at hc
    exact hc
  rw [hcov] at hp
  exact hp

end RicciGauge
end AncientKRF
