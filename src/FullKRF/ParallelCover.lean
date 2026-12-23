import FullKRF.ParallelLine
import FullKRF.SymmetricSplitting
import FullKRF.TerminalEvolution
import FullKRF.RealShrinkCover

/-! # Real classification is equivalent to parallel curvature at time zero -/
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

open Symmetry
open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Topology.Covering DifferentialGeometry.Topology.Covering.UniversalCover
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

theorem splitting_of_parallel [SimplyConnectedSpace M]
    (h : ParallelCurvature G) (hc : RiemannianMetricComplete G)
    (hp : ∀ x, PIC2 (paperRm G x)) : Nonempty (SymmetricSplitting G) := by
  induction n using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    by_cases hM : CompactSpace M
    · exact SymmetricSplitting.compact (global_of_compact_parallel hc h)
    have hn : n ≠ 0 := by
      intro hz
      let : Subsingleton M := singleton_of_dim_zero hz
      exact hM inferInstance
    obtain ⟨N,_,_,_,_,_,_,g,e,hs,hc',hp',hg⟩ :=
      split_parallel_line h hc hp hM (d := n-1) (by omega)
    obtain ⟨S⟩ := ih (n-1) (by omega) hs hc' hp'
    exact S.add_line (by omega) e hg

variable [ConnectedSpace M]

theorem symmetric_cover_of_parallel
    (h : ParallelCurvature G) (hc : RiemannianMetricComplete G)
    (hp : ∀ x, PIC2 (paperRm G x)) : Nonempty (SymmetricCover G) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  let : Inhabited M := ⟨x⟩
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := secondCountableTopology_of_sigmaCompact (𝓡 n)
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have hh : ∀ y, PIC2 (paperRm (liftedMetric G) y) := by
    rw [universalCover_liftedMetric_eq_localPull]
    exact fun y => PIC2.local_pull proj (proj_localDiffeo (I := 𝓡 n)) y (hp _)
  have hl : ParallelCurvature (liftedMetric G) := by
    rw [parallel_iff] at h ⊢
    intro y
    rw [universalCover_liftedMetric_eq_localPull,curvDerivNorm_localPullMetric,h]
  obtain ⟨S⟩ := splitting_of_parallel hl (liftedMetric_complete G hc) hh
  let D := S.C.X × EuclideanSpace ℝ (Fin S.m)
  let p : D → M := proj ∘ S.iso
  have hc : IsCoveringMap p := proj_isCoveringMap.comp_homeomorph S.iso.toHomeomorph
  have hu : Function.Surjective p :=
    DifferentialGeometry.Topology.universalCover_proj_surjective_of_pathConnected.comp S.iso.surjective
  let I := (𝓡 S.k).prod (𝓡 S.m)
  have hd : IsLocalDiffeomorph I (𝓡 n) ∞ p :=
    isLocalDiffeomorph_comp (proj_localDiffeo (I := 𝓡 n)) S.iso.isLocalDiffeomorph
  have hm : localPullMetric G p hd = S.C.g.prod euclideanMetric := by
    refine Eq.trans ?_ ((congrArg (fun k => pullbackMetricCross k S.iso)
      (universalCover_liftedMetric_eq_localPull G)).symm.trans S.metric)
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [localPullMetric_inner,pullbackMetricCross_inner,localPullMetric_inner]
    unfold p
    rw [mfderiv_comp z ((proj_contMDiff (I := 𝓡 n)).mdifferentiableAt (by simp))
      (S.iso.contMDiff.mdifferentiableAt (by simp))]
    rfl
  exact ⟨⟨S.k,S.m,S.dim,S.C,p,hd,hu,hc,hm⟩⟩

/-- The time zero condition alone is equivalent to the classification conclusion.
The Type-I hypothesis will be needed for proving this condition in general. -/
theorem RealKappa.flow_iff_parallel (h : RealKappa F κ) :
    Nonempty (RealFlowCover F) ↔ ParallelCurvature (F.S.metric 0) := by
  rw [h.flow_iff_terminal]
  exact ⟨fun ⟨P⟩ => P.parallel,fun hz =>
    symmetric_cover_of_parallel hz (F.complete 0 le_rfl) (h.pic 0 le_rfl)⟩

end Paper
end AncientKRF
end
