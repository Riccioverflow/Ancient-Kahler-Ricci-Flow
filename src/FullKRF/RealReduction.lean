import FullKRF.RealFlowInduction
import FullKRF.RealDescent

/-! # Reduction of the finite quotient problem to compact simply connected leaves -/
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
open Symmetry Factor DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Topology.Covering DifferentialGeometry.Topology.Covering.UniversalCover

theorem RealKappa.noncompact_reduction [SimplyConnectedSpace M] [NoncompactSpace M]
    (h : RealKappa F κ) (hi : F.IsTypeI) (hf : ¬ Nonempty (RealFlowCover F)) :
    ∃ d < n, ∃ P : RealLeaf.{u} d, P.Obstruction := by
  have hd : 2 < n := lt_of_not_ge (mt h.classify_le_two hf)
  obtain ⟨S⟩ := h.split_noncompact hi hd
  exact S.reduction h hi (mt h.flow_iff_parallel.mpr hf)

variable [ConnectedSpace M]

/-- Failure of the general classification would give a compact, simply
connected, unsplit example. For a noncompact input its dimension drops. -/
theorem RealKappa.reduction (h : RealKappa F κ) (hi : F.IsTypeI)
    (hf : ¬ Nonempty (RealFlowCover F)) :
    ∃ d ≤ n, (d = n → CompactSpace M) ∧ ∃ P : RealLeaf.{u} d, P.Obstruction := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  let : Inhabited M := ⟨p⟩
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := secondCountableTopology_of_sigmaCompact (𝓡 n)
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have hu : ¬ Nonempty (RealFlowCover F.lifted) := by
    rintro ⟨P⟩
    exact hf ⟨(P.descend h hi).choose⟩
  by_cases hc : CompactSpace M
  · let Q : RealLeaf.{u} n := ⟨UniversalCover M,F.lifted,h.lifted.pic,hi.lifted⟩
    obtain ⟨d,hd,H⟩ := Q.reduction h.lifted (mt h.lifted.flow_iff_parallel.mpr hu)
    exact ⟨d,hd,fun _ => hc,H⟩
  let : NoncompactSpace (UniversalCover M) := not_compactSpace_iff.mp (by
    intro H
    have hp := isCompact_range (show Continuous (proj : UniversalCover M → M) from proj_isCoveringMap.continuous)
    rw [DifferentialGeometry.Topology.universalCover_proj_surjective_of_pathConnected.range_eq] at hp
    exact hc (isCompact_univ_iff.mp hp))
  obtain ⟨d,hd,H⟩ := h.lifted.noncompact_reduction hi.lifted hu
  exact ⟨d,hd.le,fun e => (hd.ne e).elim,H⟩

theorem theorem_1_2_alternative (hp : WeakPIC2 F) (hi : F.IsTypeI)
    (hn : F.Noncollapsed κ) :
    Nonempty (RealFlowCover F) ∨
      ∃ d ≤ n, (d = n → CompactSpace M) ∧ ∃ P : RealLeaf.{u} d, P.Obstruction :=
  or_iff_not_imp_left.mpr fun hf => (realKappa_of_typeI hp hi hn).reduction hi hf

end Paper
end AncientKRF
end
