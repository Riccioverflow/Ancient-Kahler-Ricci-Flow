import FullKRF.PicKernelStable

/-! # A product exchange for all times on every simply connected noncompact Type I solution -/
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

open Isotropic.Deform Isotropic.Deform.Jacobi TwoPlanes
variable [SimplyConnectedSpace M]
local notation "Iₙ" => 𝓡 n

theorem RealKappa.positive_before (h : RealKappa F κ) (ht : t < 0) (hd : 2 ≤ n)
    (hr : ∀ y, ∀ v : TangentSpace Iₙ y, v ≠ 0 → 0 < ricciTensor (F.S.metric t) y v v)
    (hs : s ≤ t) (y : M) (v : TangentSpace Iₙ y) (hv : v ≠ 0) :
    0 < ricciTensor (F.S.metric s) y v v := by
  let : NeZero n := ⟨by omega⟩
  have hp := h.pic s (hs.trans ht.le) y
  have hh := hp.ricci y v
  rw [metricRicciAt_apply_eq_ricciTensor] at hh
  apply hh.lt_of_ne
  intro hz
  have hk := (mem_kernel_iff hp v).mpr hz.symm
  exact (hr y v hv).ne' ((mem_kernel_iff (h.pic t ht.le y) v).mp
    (kernel_mono h hd (hs.trans_lt ht) hs ht.le y hk))

theorem RealKappa.fixed_exchange_noncompact [NoncompactSpace M]
    (h : RealKappa F κ) (hi : F.IsTypeI) (hd : 3 ≤ n) :
    ∃ m, Rectangles.Fixed F m := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨a,ha,hk⟩ := kernel_stable h (by omega) p
  by_cases hr : ∀ y, ∀ v : TangentSpace Iₙ y, v ≠ 0 → 0 < ricciTensor (F.S.metric a) y v v
  · apply h.fixed_exchange_of_positive ha hr
    intro r _
    refine ⟨min r a,min_le_left _ _,h.parallel_split_of_positive hi
      ((min_le_right _ _).trans_lt ha) hd ?_⟩
    exact h.positive_before ha (by omega) hr (min_le_right _ _)
  push Not at hr
  obtain ⟨y,v,hv,hz⟩ := hr
  have hp := h.pic a ha.le
  have hh := (hp y).ricci y v
  rw [metricRicciAt_apply_eq_ricciTensor] at hh
  have hm := (mem_kernel_iff (hp y) v).mpr (hz.antisymm hh)
  have ht : ParallelNull (F.S.metric a) := by
    intro γ hγ b hb
    exact flow_parallel_null h.pic ha hγ hb
  obtain ⟨A,hA⟩ := ht.between (F.complete a ha.le) y p
  refine fixed_line h (by omega) ha ((map_ne_zero_iff A A.injective).mpr hv) ?_
  intro r hle
  rw [hk r hle,← kernel_map hp hA]
  exact ⟨v,hm,rfl⟩

end Paper
end AncientKRF
end
