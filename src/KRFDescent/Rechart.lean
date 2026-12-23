import KRFDescent.Lower

/-! # Changing charts on the same base to return to the Euclidean model. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open DifferentialGeometry.Topology.Morse
namespace AncientKRF
open Descent Product
set_option maxHeartbeats 1100000
universe u

attribute [local instance] PeakFlow.topology PeakFlow.charted PeakFlow.smooth PeakFlow.t2
  PeakFlow.sigmaCompact PeakFlow.simply
attribute [local instance] PlaneSplit.topology PlaneSplit.charted PlaneSplit.smooth
  PlaneSplit.t2 PlaneSplit.sigma PlaneSplit.simply

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {κ : ℝ}

open DifferentialGeometry.Topology

section
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V] {B : Type*} [TopologicalSpace B] {J : ModelWithCorners ℝ V B}
  [J.Boundaryless] {N : Type u} [TopologicalSpace N] [ChartedSpace B N]
  [IsManifold J ∞ N] [T2Space N]
  {S : SolutionFamily (I := J) (M := N)} {p : M}

theorem ScalarPeak.cross (Φ : M ≃ₘ⟮I,J⟯ N) (a : ScalarPeak S (Φ p)) :
    ScalarPeak ⟨fun t => pullbackMetricCross (S.metric t) Φ⟩ p := by
  have e := (metricScalar_cross (S.metric 0) Φ p).trans a.peak
  refine ⟨e,?_, a.critical.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
    metricScalar_cross (S.metric t) Φ p),?_⟩
  · intro t x
    change metricScalarAt (pullbackMetricCross (S.metric t) Φ) x ∈ _
    rw [metricScalar_cross]
    exact a.bounds _ _
  · intro z
    exact zero_ne_one ((metricScalarAt_eq_zero_of_metricRm04At_eq_zero _ _ z).symm.trans e)

end

/-- Only the real model space is changed. The carrier is unchanged and the
metric and the complex structure use the same linear recharting. -/
def PeakFlow.euclidean {d : ℕ} (P : PeakFlow.{u} 𝓘(ℝ,MorseModel d) κ) :
    PeakFlow.{u} (𝓡 d) κ := by
  let L : MorseModel d ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [MorseModel])
  let _ := linearRechart (M := P.M) L
  have : IsManifold (𝓡 d) ∞ P.M := linearRechart_isManifold (M := P.M) L ∞
  let Φ : P.M ≃ₘ⟮𝓘(ℝ,MorseModel d), 𝓡 d⟯ P.M := linearRechartDiffeomorph L ∞
  have b : ScalarPeak P.S (Φ.symm (Φ P.p)) := by rw [Φ.symm_apply_apply]; exact P.peak
  exact (b.cross Φ.symm).bundle (solution_cross Φ.symm P.solution)

end AncientKRF
