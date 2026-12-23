import FullKRF.RealKernelExtension
import FullKRF.ShrinkRealPositive

/-! # Ricci-null lines and compact irreducible slices at negative time -/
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

open Product Symmetry TwoPlanes Isotropic.Deform Isotropic.Deform.Jacobi
variable [SimplyConnectedSpace M] [NeZero n]
attribute [local instance] LineSplit.topology LineSplit.charted LineSplit.smooth
  LineSplit.t2 LineSplit.sigma LineSplit.simply


theorem WeakPIC2.split_null (h : WeakPIC2 F) (ht : t < 0)
    {x : M} {v : TangentSpace (𝓡 n) x}
    (hv : v ≠ 0) (hz : ricciTensor (F.S.metric t) x v v ≤ 0) :
    ∃ X : SmoothField (𝓡 n) M, Nonempty (LineSplit (fun _ => F.S.metric t) X (n-1)) := by
  obtain ⟨X,hu⟩ := h.unit_of_null ht hv hz
  refine ⟨X,split_line hu (fun _ => F.complete t ht.le) ?_⟩
  have hd := NeZero.ne n
  rw [finrank_euclideanSpace_fin]
  omega

theorem WeakPIC2.positive_compact [CompactSpace M] (h : WeakPIC2 F) (ht : t < 0)
    (x : M) (v : TangentSpace (𝓡 n) x) (hv : v ≠ 0) :
    0 < ricciTensor (F.S.metric t) x v v := by
  by_contra! he
  obtain ⟨X,⟨S⟩⟩ := h.split_null ht hv he
  let q : M → ℝ := Prod.snd ∘ S.F.symm
  have hq : Continuous q := continuous_snd.comp S.F.symm.continuous
  have hs : Function.Surjective q := by
    intro r
    obtain ⟨z⟩ := (inferInstance : Nonempty S.N)
    exact ⟨S.F (z,r),by simp [q]⟩
  have hc := isCompact_range hq
  rw [hs.range_eq] at hc
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) (isCompact_univ_iff.mp hc)


theorem WeakPIC2.parallel_compact_of_plane [CompactSpace M] (h : WeakPIC2 F) (ht : t < 0)
    (hs : NoCompactSplit (F.S.metric t)) (hd : 3 ≤ n)
    (hn : ¬ HasPositiveSectionalCurvature (F.S.metric t)) :
    ParallelCurvature (F.S.metric t) := by
  have hp : ParallelNull (F.S.metric t) := by
    intro γ hγ b hb
    exact flow_parallel_null h ht hγ hb
  obtain ⟨x,hx⟩ := not_forall_not.mp
    (mt (positive_sectional_of_no_real_null (h t ht.le)) hn)
  have hi := irreducible_of_no_compact_split (F.complete t ht.le) hp (flow_algebra h ht)
    (h.positive_compact ht) hs x
  exact flow_parallel_of_real_null h ht hi (by omega) hx

end Paper
end AncientKRF
end
