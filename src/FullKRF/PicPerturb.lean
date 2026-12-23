import FullKRF.PicRoundModel
import FullKRF.PinchOpen

/-! # Quantitative comparison of curvature on vectors short for the varying metric -/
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

open DifferentialGeometry.Geometry.Metric.Convergence
omit [SigmaCompactSpace M]
variable {H : SmoothRiemannianMetric (𝓡 n) M} {ε k : ℝ}

structure JetClose (H G : SmoothRiemannianMetric Iₙ M) (x : M) (ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1/8
  jet : ∀ j : ℕ, j ≤ 2 → metricDerivNorm j H G G x ≤ ε

namespace JetClose
variable {a b c d : TangentSpace (𝓡 n) x}

theorem short (h : JetClose H G x ε) (ha : H.inner x a a ≤ 1) :
    Real.sqrt (G.inner x a a) ≤ 2 := by
  have hp := metric_inner_self_nonneg G x a
  have hh := metricDifference_abs_le H G G x a a
  rw [mul_assoc,Real.mul_self_sqrt hp] at hh
  have hi := mul_le_mul_of_nonneg_right ((h.jet 0 (by decide)).trans h.small) hp
  exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [ha,hi,(abs_le.mp hh).1]⟩)

theorem inner (h : JetClose H G x ε) (ha : H.inner x a a ≤ 1) (hb : H.inner x b b ≤ 1) :
    |H.inner x a b - G.inner x a b| ≤ 4*ε := by
  apply (metricDifference_abs_le H G G x a b).trans
  have hp := h.pos
  calc
    _ ≤ ε * 2 * 2 := by gcongr <;> first | apply h.jet; decide | exact h.short ha | exact h.short hb
    _ = _ := by ring

theorem ric (h : JetClose H G x ε) (ha : H.inner x a a ≤ 1) :
    |ricciTensor H x a a - ricciTensor G x a a| ≤ 960*(n:ℝ)*ε := by
  have hh := abs_ricci_difference_bound_of_small_metric_derivatives H G x ε
    (by linarith only [h.small]) h.jet a a
  rw [finrank_euclideanSpace_fin] at hh
  apply hh.trans
  have hp := h.pos
  calc
    _ ≤ 240*(n:ℝ)*ε*2*2 := by gcongr <;> exact h.short ha
    _ = _ := by ring

theorem rm (h : JetClose H G x ε) (hg : RoundModel G k)
    (ha : H.inner x a a ≤ 1) (hb : H.inner x b b ≤ 1)
    (hc : H.inner x c c ≤ 1) (hd : H.inner x d d ≤ 1) :
    |metricRm04StandardAt H x a b c d - metricRm04StandardAt G x a b c d| ≤ 5792*ε := by
  apply (abs_metricRm04_sub_le_of_small_metric_derivatives H G x
    (by linarith only [h.small] : ε ≤ 1/2) h.jet a b c d).trans
  have hp := h.pos
  have hR := hg.riem_bound (h.short ha) (h.short hb) (h.short hc)
  calc
    _ ≤ ε * (360*2*2*2 + 16) * 2 := by
      gcongr <;> first | exact h.short ha | exact h.short hb | exact h.short hc | exact h.short hd
    _ = _ := by ring

end JetClose

end Deform

end Isotropic

end Paper
end AncientKRF
end
