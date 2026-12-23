import KRFRank.MixedReaction
import KRFRank.Holomorphic

/-! # Vanishing rough Laplacian at the mixed plane of a nonnegative solution -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator
namespace AncientKRF.TwoPlanes
open Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1700000

variable {x : M} {e : Fin 4 → TangentSpace I x}

open Set Filter DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open scoped Topology
variable [SigmaCompactSpace M] {F : AncientFlow I M}

omit [SigmaCompactSpace M] in
theorem ProductAt.cauchy (h : ProductAt g J x e)
    (hk : IsKahler g J) (hb : BKAt g J x) (a b z w : TangentSpace I x) :
    (metricRm04 g x (vec4 a b z w))^2 ≤
      metricRm04 g x (vec4 a b a b) * metricRm04 g x (vec4 z w z w) := by
  have hn := (complexBK_iff (hk.identities x)).mp hb
  have he (i j k l : TangentSpace I x) :
      metricRm04 g x (vec4 i j k l) = -paperRm g x i j k l := by
    rw [paperRm,neg_neg,metricRm04StandardAt_apply,metricRm04_apply]
  rw [he,he,he,neg_sq,neg_mul_neg,h.formula,h.formula,h.formula]
  have hz := mul_nonneg (mul_nonneg (hn (e 0) (e 0)) (hn (e 2) (e 2)))
    (sq_nonneg (area g x (e 0) (e 1) a b * area g x (e 2) (e 3) z w -
      area g x (e 2) (e 3) a b * area g x (e 0) (e 1) z w))
  linarith only [hz]

theorem mixed_rough (hd : Module.finrank ℝ E = 4)
    (hn : ∀ s : ℝ, s < 0 → ∀ y, ∀ z w : TangentSpace I y,
      0 ≤ paperRm (F.S.metric s) y z w z w)
    {t : ℝ} (ht : t < 0) (h : ProductAt (F.S.metric t) J x e)
    {a b : TangentSpace I x} (hm : Mixed (F.S.metric t) x e a b) :
    roughLap0SField (F.S.metric t) (metricRm04 (F.S.metric t)) x (vec4 a b a b) = 0 := by
  let v := vec4 (I := I) a b a b
  have he : metricRm04 (F.S.metric t) x v = 0 := h.mixed hm a b
  have hx : IsLocalMax (fun s => metricRm04 (F.S.metric s) x v) t := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    refine le_trans ?_ he.ge
    simpa only [v,paperRm,metricRm04StandardAt_apply,neg_nonneg,metricRm04_apply] using
      hn s hs x a b
  have hd' := riemann_hasDerivAt_of_solution F.S F.onPast ⟨t,ht⟩ x v
  have hv := hx.hasDerivAt_eq_zero hd'
  change roughLap0SField (F.S.metric t) (metricRm04 (F.S.metric t)) x v -
    2 * curvatureQuadraticCombination (F.S.metric t) (metricRm04 (F.S.metric t)) x v -
    ricciDrift (F.S.metric t) x v = 0 at hv
  unfold v at hv
  rwa [h.drift hm,h.reaction hm hd,mul_zero,sub_zero,sub_zero] at hv

end AncientKRF.TwoPlanes
end
