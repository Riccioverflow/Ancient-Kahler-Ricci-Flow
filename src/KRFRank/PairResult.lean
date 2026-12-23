import KRFRank.PairDecay
import KRFRank.PairCancel

/-! # Nonnegative curvature on differences of complex lines in real dimension four -/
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
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open scoped Topology
variable [SigmaCompactSpace M] {F : AncientFlow I M} {t a c : ℝ}


variable [CompactSpace M]

theorem test_nonpos_lt (hk : F.Kahler J) (hb : F.HasBK J) (hi : F.IsTypeI)
    (hd : Module.finrank ℝ E = 4) (ht : t < 0) (x : M) (u v : TangentSpace I x) :
    onPair J x u v (metricRm04 (F.S.metric t) x) ≤ 0 := by
  have hnon : ∀ c ∈ pairValues (F.S.metric t) J x, c ≤ 0 := by
    intro c hmem
    by_contra! hc
    obtain ⟨a,s,ha,hs,p,d,hd',y,w,hw,hm,hmax⟩ := remote_max hk hi ht hmem hc
    exact no_negative hk hb hd hs ha hd' hw hm hmax
  simpa only [zero_mul] using bound_of_max hnon u v

theorem difference_nonneg (hk : F.Kahler J) (hb : F.HasBK J) (hi : F.IsTypeI)
    (hd : Module.finrank ℝ E = 4) (ht : t ≤ 0) (x : M) (u v : TangentSpace I x) :
    0 ≤ difference (paperRm (F.S.metric t) x) (J x) u v := by
  have hc := onPair_cont F hk (τ := fun s : ℝ => min s 0) (b := fun _ => x)
    (continuous_id.min continuous_const) continuous_const (fun s => min_le_right s 0)
    (Harnack.Local.slot_const t x u) (Harnack.Local.slot_const t x v)
  have h : onPair J x u v (metricRm04 (F.S.metric (min t 0)) x) ≤ 0 :=
    le_of_tendsto (hc.continuousWithinAt (s := Iio t)).tendsto (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact test_nonpos_lt hk hb hi hd ((min_le_left s 0).trans_lt
        ((show s < t from hs).trans_le ht)) x u v)
  simpa only [min_eq_left ht,onPair_rm,neg_nonpos] using h

end AncientKRF.TwoPlanes
end
