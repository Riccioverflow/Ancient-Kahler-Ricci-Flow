import KRFRank.PairCancel
import KRFRank.PairValues

/-! # At a null difference the curvature reaction cannot be positive -/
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


variable [NeZero (Module.finrank ℝ E)]

theorem contact_reaction (hk : F.Kahler J) (ht : t < 0)
    (hp : ∀ s ≤ t, ∀ z : M, ∀ y w, 0 ≤ difference (paperRm (F.S.metric s) z) (J z) y w)
    (hw : weight (F.S.metric t) x u v = 1)
    (hm : difference (paperRm (F.S.metric t) x) (J x) u v = 0) :
    let g := F.S.metric t
    onPair J x u v (curvatureQuadraticCombination g (metricRm04 g) x) ≤ 0 := by
  have h := hk t ht.le
  have h0 : onPair J x u v (metricRm04 (F.S.metric t) x) = 0 := by
    rw [onPair_rm,hm,neg_zero]
  have mx (s : ℝ) (hs : s ≤ t) (z : M) (y w : TangentSpace I z) :
      onPair J z y w (metricRm04 (F.S.metric s) z) ≤ 0 * weight (F.S.metric s) z y w ^ 2 := by
    rw [onPair_rm,zero_mul,neg_nonpos]
    exact hp s hs z y w
  have he := time_max ht (sub_one_lt t) hw h0 (fun s hs => mx s hs.2 x u v)
  have hl := lap_bound h (F.complete t ht.le) hw h0 (mx t le_rfl)
  dsimp only at he ⊢
  rw [drift_extremum h hw h0 (mx t le_rfl x)] at he
  linarith only [he,hl]

theorem contact_unscaled (hk : F.Kahler J) (ht : t < 0)
    (hp : ∀ s ≤ t, ∀ z : M, ∀ y w, 0 ≤ difference (paperRm (F.S.metric s) z) (J z) y w)
    (hw : 0 < weight (F.S.metric t) x u v)
    (hm : difference (paperRm (F.S.metric t) x) (J x) u v = 0) :
    let g := F.S.metric t
    onPair J x u v (curvatureQuadraticCombination g (metricRm04 g) x) ≤ 0 := by
  let g := F.S.metric t
  let r := Real.sqrt (weight g x u v)
  have hr : 0 < r := Real.sqrt_pos.mpr hw
  have hn : weight g x (r⁻¹ • u) (r⁻¹ • v) = 1 := by
    have he : r^2 = weight g x u v := Real.sq_sqrt hw.le
    rw [weight_scale,← he]
    field_simp
  have h₀ : difference (paperRm g x) (J x) (r⁻¹ • u) (r⁻¹ • v) = 0 := by
    have he := onPair_scale J x u v (metricRm04 g x) r⁻¹
    rw [onPair_rm,onPair_rm,hm,neg_zero,mul_zero,neg_eq_zero] at he
    exact he
  have hs := contact_reaction hk ht hp hn h₀
  dsimp only at hs
  rw [onPair_scale] at hs
  exact nonpos_of_mul_nonpos_right hs (by positivity)

end AncientKRF.TwoPlanes
end
