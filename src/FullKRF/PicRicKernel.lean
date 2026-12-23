import FullKRF.PicNullEverywhere
import FullKRF.ParallelDirection

/-! # Parallel transport of the Ricci kernel from preservation of real zero planes -/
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

namespace Jacobi
open CovariantDerivative
variable {y : M}

omit [SigmaCompactSpace M] in
theorem mem_kernel_iff (h : PIC2 (paperRm G x)) (v : Tx) :
    v ∈ (ricciSharp G x).ker ↔ ricciTensor G x v v = 0 := by
  rw [ricciSharp_null,LinearMap.mem_ker]
  change ricciTensor G x v = 0 ↔ _
  constructor
  · intro he
    rw [he,zero_apply]
  intro he
  ext w
  have hr : RealPropagation.RicNonneg G x := h.ricci x
  have hh := hr.cauchy v w
  rw [he,zero_mul] at hh
  exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))

omit [SigmaCompactSpace M] in
theorem ker_planes (h : PIC2 (paperRm G x)) (v : Tx) :
    v ∈ (ricciSharp G x).ker ↔ ∀ w, paperRm G x v w v w = 0 := by
  rw [mem_kernel_iff h]
  refine ⟨fun he w => h.rm_zero_of_ricci_zero x he w v w,fun he => ?_⟩
  have hr : RealPropagation.RicNonneg G x := h.ricci x
  obtain ⟨e,_,ho,_,_,_⟩ := hr.eigenframe
  rw [← metricRicciAt_apply_eq_ricciTensor,← sectional_trace G x v e ho]
  exact Finset.sum_eq_zero fun i _ => he (e i)

omit [SigmaCompactSpace M] in
theorem kernel_map (hp : ∀ z, PIC2 (paperRm G z)) {A : Tx ≃ₗ[ℝ] TangentSpace Iₙ y}
    (ha : PreservesZero G A) :
    (ricciSharp G x).ker.map A.toLinearMap = (ricciSharp G y).ker := by
  ext z
  obtain ⟨v,rfl⟩ := A.surjective z
  have he : A v ∈ (ricciSharp G x).ker.map A.toLinearMap ↔ v ∈ (ricciSharp G x).ker := by
    constructor
    · rintro ⟨w,hw,hm⟩
      exact (A.injective hm) ▸ hw
    exact fun h => ⟨v,h,rfl⟩
  rw [he,ker_planes (hp x),ker_planes (hp y)]
  constructor
  · intro h w
    obtain ⟨w,rfl⟩ := A.surjective w
    exact (ha.real v w).mpr (h w)
  exact fun h w => (ha.real v w).mp (h _)

theorem kernel_dim [ConnectedSpace M] [NeZero n] (hp : ∀ z, PIC2 (paperRm G z))
    (hc : RiemannianMetricComplete G) (ht : ParallelNull G) (x y : M) :
    Module.finrank ℝ (ricciSharp G x).ker = Module.finrank ℝ (ricciSharp G y).ker := by
  obtain ⟨A,ha⟩ := ht.between hc x y
  exact (A.ofSubmodules _ _ (kernel_map hp ha)).finrank_eq

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end
