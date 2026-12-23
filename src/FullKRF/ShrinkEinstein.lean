import FullKRF.ShrinkInward
import FullKRF.PicEinstein
import FullKRF.ParallelShrink

/-! # Strictly PIC₂ compact simply connected shrinking solitons are Einstein -/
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

open Isotropic Isotropic.Deform
namespace CompactShrink
variable [NeZero n] (C : CompactShrink.{u} n)

theorem scal_pos (y : C.X) : 0 < metricScalarAt C.g y := by
  have hn : RealPropagation.RicNonneg C.g y := (C.pic y).ricci y
  obtain ⟨E,l,he,hl,h0,hs⟩ := hn.eigenframe
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
  have hp := C.positive y (E 0) (E.ne_zero 0)
  rw [eigen_ric he hl,ite_eq_left rfl] at hp
  rw [← hs]
  exact hp.trans_le (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ _))

omit [NeZero n] in
theorem plane_range : IsCompact (planes C.g) := by
  let : IsManifold (𝓡 n) 1 C.X := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace C.X := Manifold.metrizableSpace (𝓡 n) C.X
  let : T3Space C.X := inferInstance
  let : T2Space (TangentBundle (𝓡 n) C.X) := inferInstance
  rw [← C.soliton.ancient_slice]
  exact planes_compact _ (by norm_num)

theorem terminal_floor (h : Strict C.g 0) : Deform.floor C.g (1/n) := by
  let : IsManifold (𝓡 n) 1 C.X := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace C.X := Manifold.metrizableSpace (𝓡 n) C.X
  let : T3Space C.X := inferInstance
  let : T2Space (TangentBundle (𝓡 n) C.X) := inferInstance
  refine ((C.soliton.inward C.pic).endpoint (fun y => (C.pic y).ricci y)
    C.scal_pos C.plane_range ?_ h).2
  rw [← C.soliton.ancient_slice]
  exact attained _ (by norm_num) (by rw [C.soliton.ancient_slice]; exact C.scal_pos)

theorem einstein_strict (hd : n ≠ 2) (h : Strict C.g 0) (y : C.X)
    (v w : TangentSpace (𝓡 n) y) : ricciTensor C.g y v w = 1/2 * C.g.inner y v w := by
  obtain ⟨_,hc⟩ := (C.terminal_floor h).constant (fun y => (C.pic y).ricci y) hd
  exact C.einstein_of_constant (fun y z => (hc y).trans (hc z).symm) y v w

end CompactShrink

end Paper
end AncientKRF
end
