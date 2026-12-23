import FullKRF.CoreMaps

/-! # Compression and persistence of the marked compact slice under smooth convergence -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Paper
open RealBackward
namespace Soul
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F κ}

open RealReduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle


open Set
variable {p : M} {W R : ℝ}

set_option backward.isDefEq.respectTransparency false

theorem move_on_sequence (c : Seed B) (hp : ∀ i, B.p i = p)
    (hw : 0 ≤ W) (C : Core (space c).metric (space c).basepoint W)
    (hr : 0 < R) (Z : Type u) [TopologicalSpace Z]
    [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z] :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ i in atTop,
      Shrinks Z (region c p R i) (region c p (2*W+1) i) (region c p D i) := by
  obtain ⟨K,hK,hk⟩ := chart_inverse c hp hr
  obtain ⟨L,hL,hm⟩ := C.move K hK
  obtain ⟨D,hD,hd⟩ := chart_compact c hp hL
  refine ⟨D,hD,?_⟩
  filter_upwards [hk,hd,chart_radius c hp hw] with i hi hu hs
  refine (hm Z).pull hi.1 hi.2.1 hu.1 hu.2 ?_ hi.2.2
  rintro _ ⟨z,rfl⟩
  exact hs (C.small z)

theorem survives_on_sequence (c : Seed B) (hp : ∀ i, B.p i = p)
    (hw : 0 ≤ W) (C : Core (space c).metric (space c).basepoint W)
    (hr : 0 < R) :
    ∀ᶠ i in atTop, ¬ Vanishes C.X (region c p (2*W+1) i) (region c p R i) := by
  obtain ⟨_,_,hk⟩ := chart_inverse c hp hr
  have hs := isCompact_range C.slice.continuous
  filter_upwards [hk,chart_domain c hs,chart_radius c hp hw] with i hi hd hm
  intro h
  let f : ContinuousMap C.X M :=
    ⟨(chart c i) ∘ C.slice,
      ((chart c i).contMDiffOn.continuousOn.mono hd).comp_continuous
        C.slice.continuous (fun z => mem_range_self z)⟩
  apply C.essential
  exact h.push hi.1 (f := f) (fun z => hm (C.small z))
    (fun z => (chart c i).left_inv (hd (mem_range_self z)))

end Soul

end Paper
end AncientKRF
end
