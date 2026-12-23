import FullKRF.RealIrreducible
import FullKRF.PicBlockSplit

/-! # Unsplit compact shrinkers with a real flat plane are symmetric -/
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

open TwoPlanes Symmetry Isotropic.Deform Isotropic.Deform.Jacobi

theorem CompactShrink.irreducible [NeZero n] (C : CompactShrink.{u} n)
    (hs : NoCompactSplit C.g) (x : C.X) : IrreducibleAt C.g x := by
  have hp : ParallelNull C.g := by
    intro γ hγ b hb
    exact shrinker_parallel_null C.soliton C.pic hγ hb
  exact irreducible_of_no_compact_split C.soliton.complete hp
    (shrinker_algebra C.soliton C.pic) C.positive hs x

theorem CompactShrink.Obstruction.positive {C : CompactShrink.{u} n}
    (h : C.Obstruction) : HasPositiveSectionalCurvature C.g := by
  have hd := h.high
  let : NeZero n := ⟨by omega⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty C.X)
  exact h.positive_of_irreducible (C.irreducible h.unsplit x)

theorem CompactShrink.symmetric_of_flat_plane (C : CompactShrink.{u} n)
    (hs : NoCompactSplit C.g) (hn : ¬ HasPositiveSectionalCurvature C.g) :
    GlobalSymmetry C.g := by
  by_cases hd : n ≤ 3
  · exact C.symmetric_low hd
  let : NeZero n := ⟨by omega⟩
  obtain ⟨x,hx⟩ := not_forall_not.mp (mt (positive_sectional_of_no_real_null C.pic) hn)
  exact C.symmetric_real_null (C.irreducible hs x) hx

theorem RealKappa.parallel_split_of_positive [SimplyConnectedSpace M] [NoncompactSpace M]
    (h : RealKappa F κ) (hi : F.IsTypeI) (ht : t < 0) (hd : 3 ≤ n)
    (hr : ∀ y, ∀ v : TangentSpace (𝓡 n) y, v ≠ 0 → 0 < ricciTensor (F.S.metric t) y v v) :
    HasParallelSplit (F.S.metric t) := by
  let : NeZero n := ⟨by omega⟩
  have hp : ParallelNull (F.S.metric t) := by
    intro γ hγ b hb
    exact flow_parallel_null h.pic ht hγ hb
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  exact parallel_split (F.complete t ht.le) hp (flow_algebra h.pic ht) hr
    (h.reducible hi ht hd x)

end Paper
end AncientKRF
end
