import KRFDescent.Factor

/-! # The base metric, complex structure and normalized point. -/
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

section
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {S : SolutionFamily (I := I) (M := M)} {p : M}

omit [SigmaCompactSpace M] in
theorem ScalarPeak.two (a : ScalarPeak S p) : 2 ≤ Module.finrank ℝ E := by
  by_contra! h
  exact a.nonflat (metricRm04At_eq_zero_of_finrank_le_one _ (by omega) _)

def ScalarPeak.bundle [SimplyConnectedSpace M] {J : TangentJ I M}
    (a : ScalarPeak S p) (h : EternalKappaSolution S J κ) : PeakFlow.{u} I κ := by
  have : NeZero (Module.finrank ℝ E) := ⟨by have := a.two; omega⟩
  exact ⟨M,h.noncompact a,p,S,J,h,a⟩

end

namespace Product.PlaneSplit

variable {P : PeakFlow.{u} 𝓘(ℝ,E) κ} {d : ℕ} (L : PlaneSplit P.S.metric P.J d)

def baseJ : TangentJ 𝓘(ℝ,MorseModel d) L.N :=
  project (project (cross L.F P.J))

theorem rotates : Rotates (cross L.F P.J) := by
  intro p
  have inj : Function.Injective
      (mfderiv ((𝓘(ℝ,MorseModel d).prod 𝓘(ℝ,ℝ)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E) L.F p) :=
    (L.F.mfderivToContinuousLinearEquiv (x := p) (by simp)).injective
  apply inj
  exact (cross_apply L.F P.J p ((0,0),1)).trans (L.rotate p)

theorem base_solution : EternalKappaSolution ⟨L.h⟩ L.baseJ (κ/4) := by
  have eq : (fun t => pullbackMetricCross (P.S.metric t) L.F) =
      (fun t => planeMetric (L.h t)) := funext L.iso
  have h := solution_cross L.F P.solution
  rw [eq] at h
  exact solution_factor h L.rotates L.complete

theorem scalar (t : ℝ) (q : (L.N × ℝ) × ℝ) :
    P.S.scalar t (L.F q) = metricScalarAt (L.h t) q.1.1 := by
  change metricScalarAt (P.S.metric t) _ = _
  rw [← metricScalar_cross (P.S.metric t) L.F, L.iso]
  exact plane_scalar (L.h t) q

def point : L.N := (L.F.symm P.p).1.1

theorem base_peak : ScalarPeak ⟨L.h⟩ L.point := by
  have eq (t : ℝ) : P.S.scalar t P.p = metricScalarAt (L.h t) L.point := by
    have e := L.scalar t (L.F.symm P.p)
    rw [L.F.apply_symm_apply] at e
    exact e
  have peak := (eq 0).symm.trans P.peak.peak
  refine ⟨peak,?_,P.peak.critical.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => (eq t).symm),?_⟩
  · intro t x
    have e := P.peak.bounds t (L.F ((x,0),0))
    rw [L.scalar] at e
    exact e
  · intro z
    exact zero_ne_one ((metricScalarAt_eq_zero_of_metricRm04At_eq_zero _ _ z).symm.trans peak)

def lower : PeakFlow.{u} 𝓘(ℝ,MorseModel d) (κ/4) :=
  L.base_peak.bundle L.base_solution

end Product.PlaneSplit
end AncientKRF
