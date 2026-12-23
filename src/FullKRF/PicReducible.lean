import FullKRF.PicRealNullParallel

/-! # Irreducible curvature forces positive Ricci and fails on a noncompact Type I solution -/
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

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open CurvatureTrace Symmetry
namespace Jacobi
omit [SigmaCompactSpace M] in
theorem IrreducibleAt.positive (hi : IrreducibleAt G x) (hp : PIC2 (paperRm G x))
    (hd : 2 ≤ n) (v : Tx) (hv : v ≠ 0) : 0 < ricciTensor G x v v := by
  by_contra! hh
  have hr := hp.ricci x v
  rw [metricRicciAt_apply_eq_ricciTensor] at hr
  have hk (a b : Tx) : operator G x a b v = 0 := by
    apply inner_ext_at G x
    intro w
    have h := hp.rm_zero_of_ricci_zero x (hh.antisymm hr) w a b
    rw [(Eternal.algebraic G x).pair_swap,paperRm,eq_inner_riem,neg_eq_zero] at h
    rw [G.symm x _ w,G.symm x 0 w,map_zero]
    exact h
  let E := Submodule.span ℝ ({v} : Set Tx)
  have he : E = ⊤ := by
    apply top_unique
    intro y _
    refine hi E ?_ (Submodule.subset_span (mem_singleton v)) hv y
    intro a b z hz
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_smul,hk,smul_zero]
    exact E.zero_mem
  have he' : Module.finrank ℝ E = 1 := finrank_span_singleton hv
  rw [he,finrank_top,show Module.finrank ℝ Tx = n from finrank_euclideanSpace_fin] at he'
  omega

theorem reducible_noncompact [ConnectedSpace M] [NoncompactSpace M]
    (h : RealKappa F κ) (hi : F.IsTypeI) (hn : Nonflat F) (ht : t < 0)
    (hd : 3 ≤ n) (x : M) : ¬ IrreducibleAt (gₜ) x := by
  let : NeZero n := ⟨by omega⟩
  intro hir
  have hp : ParallelNull (gₜ) := by
    intro γ hγ b hb
    exact flow_parallel_null h.pic ht hγ hb
  have hs := parallel_of_irreducible (F.complete t ht.le) hp (flow_algebra h.pic ht x)
    hir (by omega) (restricted_everywhere h hi hn ht)
  exact not_compactSpace_iff.mpr (inferInstance : NoncompactSpace M)
    (hs.radial.compact (F.complete t ht.le) (by omega) x
      (hir.positive (h.pic t ht.le x) (by omega)))

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end
