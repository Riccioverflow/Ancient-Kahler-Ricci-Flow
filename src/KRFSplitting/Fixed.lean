import KRFSplitting.Gauge
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.GaugeCovariance

/-! # The pulled Ricci endomorphism on the fixed initial tangent bundle. -/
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

namespace RicciGauge
variable (G : RicciGauge S)

def pulled (t : ℝ) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (G.U t x).symm.toContinuousLinearMap.comp
    ((ricciSharp (S.metric t) x).comp (G.U t x).toContinuousLinearMap)

omit [CompleteSpace E] [I.Boundaryless] in
theorem apply_pulled (t : ℝ) (x : M) (v : TangentSpace I x) :
    G.U t x (G.pulled t x v) = ricciSharp (S.metric t) x (G.U t x v) :=
  (G.U t x).apply_symm_apply _

omit [CompleteSpace E] [I.Boundaryless] in
theorem inner_pulled (t : ℝ) (x : M) (v w : TangentSpace I x) :
    (S.metric 0).inner x (G.pulled t x v) w =
      ricciTensor (S.metric t) x (G.U t x v) (G.U t x w) := by
  rw [← G.iso t, G.apply_pulled, inner_ricciSharp]

omit [CompleteSpace E] [I.Boundaryless] in
theorem rank_pulled (t : ℝ) (x : M) :
    Module.finrank ℝ (G.pulled t x).range =
      Module.finrank ℝ (ricciSharp (S.metric t) x).range := by
  let e := (G.U t x).toLinearEquiv
  have he : (G.pulled t x).range.map e.toLinearMap = (ricciSharp (S.metric t) x).range := by
    ext v
    constructor
    · rintro ⟨_,⟨w,rfl⟩,rfl⟩
      exact ⟨G.U t x w, (G.apply_pulled t x w).symm⟩
    · rintro ⟨w,rfl⟩
      obtain ⟨u,rfl⟩ := (G.U t x).surjective w
      exact ⟨_,⟨u,rfl⟩,G.apply_pulled t x u⟩
  rw [← he]
  exact (e.finrank_map_eq _).symm

omit [I.Boundaryless] in
theorem pulled_symm (t : ℝ) (x : M) (v w : TangentSpace I x) :
    (S.metric 0).inner x (G.pulled t x v) w =
      (S.metric 0).inner x v (G.pulled t x w) := by
  rw [(S.metric 0).symm x v, G.inner_pulled, G.inner_pulled, ricciTensor_symm]

variable [SigmaCompactSpace M] (h : EternalKappaSolution S J κ)
include h

theorem pulled_nonneg (t : ℝ) (x : M) (v : TangentSpace I x) :
    0 ≤ (S.metric 0).inner x (G.pulled t x v) v := by
  rw [G.inner_pulled, ← metricRicciAt_apply_eq_ricciTensor]
  exact ricci_nonneg (h.kahler t) x (h.bk t x) _

theorem commutes (t : ℝ) (x : M) (v : TangentSpace I x) :
    G.U t x (J x v) = J x (G.U t x v) := by
  let L := (J x).toContinuousLinearMap
  have cf (s : ℝ) (_ : s ∈ (univ : Set ℝ)) (y : M) (u w : TangentSpace I y) :
      HasDerivWithinAt (fun q => (S.metric q).inner y u w)
        (-2 * ricciTensor (S.metric s) y u w) univ s := by
    rw [← metricRicciAt_apply_eq_ricciTensor]
    exact (h.equation s y u w).hasDerivWithinAt
  apply ricci_ode_unique_on_interval ordConnected_univ (mem_univ (0 : ℝ)) S.metric cf x
      (fun s => G.U s x (J x v)) (fun s => J x (G.U s x v)) _ _ _ (mem_univ t)
  · exact fun s _ => (G.ode s x _).hasDerivWithinAt
  · intro s _
    have d := (hasDerivAt_const s L).clm_apply (G.ode s x v)
    apply d.hasDerivWithinAt.congr_deriv
    change (0 : TangentSpace I x) + J x (ricciSharp _ x _) = _
    rw [zero_add, sharp_eq_raised, sharp_eq_raised, (h.kahler s).ricci_commutes]
  · rw [G.initial]
    rfl

theorem pulled_deriv (t : ℝ) (x : M) (v w : TangentSpace I x) :
    HasDerivAt (fun s => (S.metric 0).inner x (G.pulled s x v) w)
      (lapRic S t x (G.U t x v) (G.U t x w) +
        2 * curvatureRicciContractionAt (S.metric t) x (vec2 (G.U t x v) (G.U t x w))) t := by
  simp_rw [G.inner_pulled]
  exact ricci_moving_deriv h.solution t (h.kahler t) x (h.bk t x) (G.ode t x v) (G.ode t x w)

end RicciGauge
end AncientKRF
