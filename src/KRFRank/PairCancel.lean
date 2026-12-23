import KRFRank.PairDrift
import KRFRank.PairTime
import KRFRank.PairLaplacian

/-! # Cancellation of the drift and exclusion of a negative contact -/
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


omit [SigmaCompactSpace M] [I.Boundaryless] [CompleteSpace E] in
theorem length_path (g : SmoothRiemannianMetric I M) (x : M) (u : TangentSpace I x) :
    HasDerivAt (fun t => g.inner x (ricPath g x u t) (ricPath g x u t))
      (2 * ricciTensor g x u u) 0 := by
  let r := ricciSharp g x u
  have he : (fun t => g.inner x (ricPath g x u t) (ricPath g x u t)) =
      fun t : ℝ => g.inner x u u + t * (2 * ricciTensor g x u u) +
        t^2 * g.inner x r r := by
    funext t
    dsimp only [r,ricPath]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
      g.symm x u (ricciSharp g x u),inner_ricciSharp]
    ring
  rw [he]
  have hd := hasDerivAt_id' (0:ℝ)
  have hh := ((hd.mul_const (2 * ricciTensor g x u u)).const_add (g.inner x u u)).add
    ((hd.pow 2).mul_const (g.inner x r r))
  refine hh.congr_deriv ?_
  norm_num

omit [SigmaCompactSpace M] in
theorem drift_extremum (hk : IsKahler g J) (hw : weight g x u v = 1)
    (hm : onPair J x u v (metricRm04 g x) = c)
    (hb : ∀ y z, onPair J x y z (metricRm04 g x) ≤ c * weight g x y z ^ 2) :
    onPair J x u v (ricciDrift g x) = 2*c*rate g x u v := by
  have hd : HasDerivAt (fun t => weight g x (ricPath g x u t) (ricPath g x v t))
      (rate g x u v) 0 := (length_path g x u).add (length_path g x v)
  have he := (pair_drift hk x u v).sub ((hd.pow 2).const_mul c)
  have h0 (y : TangentSpace I x) : ricPath g x y 0 = y := by simp [ricPath]
  have hm' : IsLocalMax (fun t => onPair J x (ricPath g x u t) (ricPath g x v t) (metricRm04 g x) -
      c * weight g x (ricPath g x u t) (ricPath g x v t) ^ 2) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [h0,h0,hw,hm,one_pow,mul_one,sub_self]
    exact sub_nonpos.mpr (hb _ _)
  have h := hm'.hasDerivAt_eq_zero he
  rw [h0,h0,hw] at h
  norm_num at h
  linarith only [h]

theorem no_negative (hk : F.Kahler J) (hb : F.HasBK J) (hd : Module.finrank ℝ E = 4)
    (ht : t < 0) (ha : a < t) (hc : 0 < c) (hw : weight (F.S.metric t) x u v = 1)
    (hm : onPair J x u v (metricRm04 (F.S.metric t) x) = c)
    (hp : ∀ s ∈ Icc a t, ∀ y : M, ∀ z w,
      onPair J y z w (metricRm04 (F.S.metric s) y) ≤ c * weight (F.S.metric s) y z w ^ 2) :
    False := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have h := hk t ht.le
  have mx := hp t ⟨ha.le,le_rfl⟩
  have he := time_max ht ha hw hm (fun s hs => hp s hs x u v)
  have hl := lap_bound h (F.complete t ht.le) hw hm mx
  have hr := extremal_reaction h (hb t ht.le x) hd hc hw hm (mx x)
  dsimp only at he
  rw [drift_extremum h hw hm (mx x)] at he
  linarith only [he,hr,hl]

end AncientKRF.TwoPlanes
end
