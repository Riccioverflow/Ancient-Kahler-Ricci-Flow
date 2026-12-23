import FullKRF.PicImprovement
import FullKRF.ParallelCover
import FullKRF.RealDescent
import FullKRF.ContractibleFlat

/-! # Consequences of the sign improvement in Corollary 2.16 -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open DifferentialGeometry.Topology.Covering DifferentialGeometry.Topology.Covering.UniversalCover
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open Symmetry

variable [ConnectedSpace M]

theorem weakPIC1_iff_weakPIC2 (F : AncientFlow (𝓡 n) M) : WeakPIC1 F ↔ WeakPIC2 F :=
  ⟨WeakPIC1.pic2,WeakPIC2.pic1⟩

theorem corollary_2_16_iff_parallel (hp : WeakPIC1 F) (hi : F.IsTypeI)
    (hc : F.Noncollapsed κ) :
    Nonempty (RealFlowCover F) ↔ ParallelCurvature (F.S.metric 0) :=
  (hp.realKappa hi hc).flow_iff_parallel

theorem corollary_2_16_kahler (hp : WeakPIC1 F) (hi : F.IsTypeI) (hc : F.Noncollapsed κ) (hj : F.Kahler J) :
    ∃ P : RealFlowCover F, Subsingleton (coveringDeckGroup P.projection) :=
  theorem_1_2_kahler (hp.realKappa hi hc) hj

theorem corollary_2_16_kahler_lift [LocallyPathConnectedSpace M]
    [SemilocallySimplyConnectedSpace M] [Inhabited M] [SecondCountableTopology M]
    {A : TangentJ (𝓡 n) (UniversalCover M)}
    (hp : WeakPIC1 F) (hi : F.IsTypeI) (hc : F.Noncollapsed κ) (hj : F.lifted.Kahler A) :
    Nonempty (RealFlowCover F) :=
  ⟨(theorem_1_2_kahler_lift (hp.realKappa hi hc) hj).choose⟩

omit [ConnectedSpace M] in
theorem corollary_2_16_contractible [ContractibleSpace M] (hp : WeakPIC1 F)
    (hi : F.IsTypeI) (hc : F.Noncollapsed κ) :
    ∃ P : RealFlowCover F, P.k = 0 ∧ Subsingleton (coveringDeckGroup P.projection) :=
  theorem_1_2_contractible (hp.realKappa hi hc) hi

end Paper
end AncientKRF
end
