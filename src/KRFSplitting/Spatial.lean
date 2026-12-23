import KRFSplitting.Fixed
import DifferentialGeometry.Geometry.Curvature.RicciPullbackDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Regularity.Joint

/-! # Joint regularity and the spatial Ricci Laplacian

The proof identifying the two realizations of the second derivative adapts
the private ricciNabla2WMP_eq_metricNabla2Ric proof in DifferentialGeometry/
Geometry/Flow/RicciFlow/HamiltonHarnack/Evolution.lean (Apache-2.0, see
DifferentialGeometry-LICENSE and DifferentialGeometry-NOTICE). It uses only
uniqueness of spatial derivatives and has no curvature-operator sign premise.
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

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open CovariantDerivative

namespace RicciGauge
variable (G : RicciGauge S)

omit [CompleteSpace E] [I.Boundaryless] in
theorem smooth_slice (t : ℝ) : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x : M => (⟨x, (G.U t x).toContinuousLinearMap⟩ :
      TotalSpace (E →L[ℝ] E) (fun y => TangentSpace I y →L[ℝ] TangentSpace I y))) :=
  G.smooth.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)

omit [CompleteSpace E] [I.Boundaryless] in
theorem smooth_slice_inv (t : ℝ) : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x : M => (⟨x, (G.U t x).symm.toContinuousLinearMap⟩ :
      TotalSpace (E →L[ℝ] E) (fun y => TangentSpace I y →L[ℝ] TangentSpace I y))) :=
  G.smooth_inv.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)

theorem pulled_smooth (hs : IsSolutionOn S (RealTimeInterval.univ 0)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : ℝ × M => (⟨p.2, G.pulled p.1 p.2⟩ :
        TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))) := by
  have h := ricciSharp_family_contMDiffOn S hs
  rw [show (RealTimeInterval.univ 0).regular = univ from rfl, univ_prod_univ, contMDiffOn_univ] at h
  exact G.smooth_inv.clm_bundle_comp (h.clm_bundle_comp G.smooth)

end RicciGauge

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem second_ricci_eq

    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) :
    ricciNabla2WeakMaximumPrinciple (I := I) S t =
      metricNabla2Ric (I := I) (M := M) (S.metric t) := by
  have hW1 : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 (S.connection t) (S.ricci t)
      (ricciNablaWeakMaximumPrinciple (I := I) S t) :=
    (ricciSpatialWeakMaximumPrinciple (I := I) S).1 t
  have hM1 : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 (S.connection t) (S.ricci t)
      (metricNablaRic (I := I) (M := M) (S.metric t)) := by
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov, metricNablaRic] using
      (TensorNabla.Iterated.totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 2
        (metricCov (I := I) (M := M) (S.metric t))
        (metricRicci (I := I) (M := M) (S.metric t))
        (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          2 (metricCov (I := I) (M := M) (S.metric t))
          (metricCov_smooth (I := I) (M := M) (S.metric t))
          (metricRicci (I := I) (M := M) (S.metric t))))
  have hFirst : ricciNablaWeakMaximumPrinciple (I := I) S t =
      metricNablaRic (I := I) (M := M) (S.metric t) :=
    TensorNabla.Naturality.totalNabla0SRealizes_unique hW1 hM1
  have hW2 : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 3 (S.connection t)
      (ricciNablaWeakMaximumPrinciple (I := I) S t) (ricciNabla2WeakMaximumPrinciple (I := I) S t) :=
    (ricciSpatialWeakMaximumPrinciple (I := I) S).2 t
  have hM2 : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 3 (S.connection t)
      (metricNablaRic (I := I) (M := M) (S.metric t))
      (metricNabla2Ric (I := I) (M := M) (S.metric t)) := by
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov, metricNabla2Ric] using
      (TensorNabla.Iterated.totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 3
        (metricCov (I := I) (M := M) (S.metric t))
        (metricNablaRic (I := I) (M := M) (S.metric t))
        (TensorNabla.Regularity.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          3 (metricCov (I := I) (M := M) (S.metric t))
          (metricCov_smooth (I := I) (M := M) (S.metric t))
          (metricNablaRic (I := I) (M := M) (S.metric t))))
  rw [hFirst] at hW2
  exact TensorNabla.Naturality.totalNabla0SRealizes_unique hW2 hM2

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem lapRic_rough (S : SolutionFamily (I := I) (M := M)) (t : ℝ) (x : M)
    (v w : TangentSpace I x) :
    lapRic S t x v w = roughLap0STensor (S.metric t)
      (metricNabla2Ric (S.metric t) x) (vec2 v w) := by
  rw [lapRic, second_ricci_eq, roughLap0STensor_apply]

end AncientKRF
