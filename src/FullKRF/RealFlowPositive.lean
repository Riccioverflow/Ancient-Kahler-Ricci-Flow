import FullKRF.RealFlowInduction
import FullKRF.RealSymmetricLater
import FullKRF.RealHermitian
import FullKRF.RealRicciSlice

/-! # An unsplit compact exception must have strictly positive real planes in the distant past -/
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
open Symmetry TwoPlanes Isotropic.Deform Isotropic.Deform.Jacobi

namespace RealLeaf.Obstruction
variable {P : RealLeaf.{u} n} (h : P.Obstruction)
include h

theorem no_cover : ¬ Nonempty (RealFlowCover P.flow) := by
  obtain ⟨_,hn⟩ := h.nc
  exact mt (realKappa_of_typeI P.pic P.typeI hn).flow_iff_parallel.mp h.varies

theorem no_complex (J : TangentJ (𝓡 n) P.X) : ¬ P.flow.Kahler J := by
  obtain ⟨_,hn⟩ := h.nc
  exact fun hj => h.no_cover ⟨(theorem_1_2_kahler (realKappa_of_typeI P.pic P.typeI hn) hj).choose⟩

theorem no_parallel (ht : t ≤ 0) : ¬ ParallelCurvature (P.flow.S.metric t) := by
  have hd := h.dim
  let : NeZero n := ⟨by omega⟩
  let : CompactSpace P.X := h.compact
  exact fun hh => h.varies (parallel_later (typeI_uniform P.typeI) ht le_rfl hh)

theorem no_early_split :
    ∃ b < (0:ℝ), ∀ t ≤ b, ¬ HasParallelSplit (P.flow.S.metric t) := by
  have hd := h.dim
  let : NeZero n := ⟨by omega⟩
  let : CompactSpace P.X := h.compact
  obtain ⟨_,hn⟩ := h.nc
  by_contra! he
  have ht : (-1:ℝ) < 0 := by norm_num
  obtain ⟨_,hm⟩ := (realKappa_of_typeI P.pic P.typeI hn).fixed_exchange_of_positive ht
    (P.pic.positive_compact ht) he
  exact h.unsplit (split_of_fixed P.pic P.typeI hm)

/-- On the whole sufficiently negative tail there is neither a real
flat plane nor a reducible curvature representation. -/
theorem early_positive :
    ∃ b < (0:ℝ), ∀ t ≤ b, HasPositiveSectionalCurvature (P.flow.S.metric t) ∧
      ∀ x, IrreducibleAt (P.flow.S.metric t) x := by
  have hd := h.dim
  let : NeZero n := ⟨by omega⟩
  let : CompactSpace P.X := h.compact
  obtain ⟨b,hb,hs⟩ := h.no_early_split
  refine ⟨b,hb,fun t ht => ?_⟩
  have ht' := ht.trans_lt hb
  have hp : ParallelNull (P.flow.S.metric t) := by
    intro γ hγ r hr
    exact flow_parallel_null P.pic ht' hγ hr
  have hir (x : P.X) : IrreducibleAt (P.flow.S.metric t) x := by
    by_contra hn
    exact hs t ht (parallel_split (P.flow.complete _ ht'.le) hp
      (flow_algebra P.pic ht') (P.pic.positive_compact ht') hn)
  refine ⟨positive_sectional_of_no_real_null (P.pic t ht'.le) ?_,hir⟩
  intro x hx
  exact h.no_parallel ht'.le
    (flow_parallel_of_real_null P.pic ht' (hir x) (by omega) hx)

end RealLeaf.Obstruction

end Paper
end AncientKRF
end
