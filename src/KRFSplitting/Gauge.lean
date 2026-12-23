import KRFSplitting.Pair
import KRFReduction.Peak
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.MetricGauge

/-!
# A single metric gauge on the entire time axis

At time zero the gauge is the identity. The domain always carries the
time-zero metric, with no global triviality assumption on TM.
-/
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

structure RicciGauge (S : SolutionFamily (I := I) (M := M)) where
  U : ℝ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x
  initial : ∀ x, U 0 x = ContinuousLinearEquiv.refl ℝ (TangentSpace I x)
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p : ℝ × M => (⟨p.2, (U p.1 p.2).toContinuousLinearMap⟩ :
      TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
  smooth_inv : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p : ℝ × M => (⟨p.2, (U p.1 p.2).symm.toContinuousLinearMap⟩ :
      TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
  ode : ∀ t x v, HasDerivAt (fun s => U s x v) (ricciSharp (S.metric t) x (U t x v)) t
  iso : ∀ t x v w, (S.metric t).inner x (U t x v) (U t x w) = (S.metric 0).inner x v w

theorem exists_ricciGauge (hs : IsSolutionOn S (RealTimeInterval.univ 0)) :
    Nonempty (RicciGauge S) := by
  let ι₀ := fun x : M => ContinuousLinearEquiv.refl ℝ (TangentSpace I x)
  have hi : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (ι₀ x).toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))) :=
    contMDiff_id.clm_bundle_id
  obtain ⟨U, h0, hu, hv, hd, hm⟩ := exists_uhlenbeck_isometry_on_interval
    (F := E) (V := TangentSpace I) S hs ordConnected_univ (mem_univ (0 : ℝ))
    (subset_univ _) (S.metric 0).toRiemannianMetric ι₀ hi (fun _ _ _ => rfl)
  rw [univ_prod_univ, contMDiffOn_univ] at hu hv
  exact ⟨⟨U, h0, hu, hv, fun t x v => hasDerivWithinAt_univ.mp (hd x v t (mem_univ _)),
    fun t => hm t (mem_univ _)⟩⟩

end AncientKRF
