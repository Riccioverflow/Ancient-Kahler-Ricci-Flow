import KRFRank.PairTest
import KRFRank.Holomorphic
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.PeriodicComparison

/-! # One-sided time derivative at a spacetime extremum -/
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


def rate (g : SmoothRiemannianMetric I M) (x : M) (u v : TangentSpace I x) : ℝ :=
  2 * ricciTensor g x u u + 2 * ricciTensor g x v v

omit [I.Boundaryless] in
theorem weight_time (F : AncientFlow I M) (ht : t < 0) (x : M)
    (u v : TangentSpace I x) :
    HasDerivAt (fun s => weight (F.S.metric s) x u v) (-rate (F.S.metric t) x u v) t := by
  have h := ((F.equation t ht.le x u u).add (F.equation t ht.le x v v)).hasDerivAt (Iic_mem_nhds ht)
  rw [metricRicciAt_apply_eq_ricciTensor,metricRicciAt_apply_eq_ricciTensor] at h
  refine h.congr_deriv ?_
  unfold rate
  ring

omit [BoundarylessManifold I M] in
theorem pair_evolution (F : AncientFlow I M) (J : TangentJ I M) (ht : t < 0)
    (x : M) (u v : TangentSpace I x) :
    let g := F.S.metric t
    HasDerivAt (fun s => onPair J x u v (metricRm04 (F.S.metric s) x))
      (onPair J x u v (roughLap0SField g (metricRm04 g) x) -
        2 * onPair J x u v (curvatureQuadraticCombination g (metricRm04 g) x) -
        onPair J x u v (ricciDrift g x)) t := by
  let g := F.S.metric t
  have he (w : Fin 4 → TangentSpace I x) :
      HasDerivAt (fun s => metricRm04 (F.S.metric s) x w)
        (roughLap0SField g (metricRm04 g) x w -
        2 * curvatureQuadraticCombination g (metricRm04 g) x w - ricciDrift g x w) t :=
    riemann_hasDerivAt_of_solution F.S F.onPast ⟨t,ht⟩ x w
  have hp := ((he (vec4 u (J x u) u (J x u))).add
    (he (vec4 v (J x v) v (J x v)))).sub
    ((he (vec4 u (J x u) v (J x v))).const_mul 2)
  refine hp.congr_deriv ?_
  unfold onPair g
  ring

theorem time_max (ht : t < 0) (ha : a < t) (hw : weight (F.S.metric t) x u v = 1)
    (hm : onPair J x u v (metricRm04 (F.S.metric t) x) = c)
    (hp : ∀ s ∈ Icc a t,
      onPair J x u v (metricRm04 (F.S.metric s) x) ≤ c * weight (F.S.metric s) x u v ^ 2) :
    let g := F.S.metric t
    0 ≤ onPair J x u v (roughLap0SField g (metricRm04 g) x) -
      2 * onPair J x u v (curvatureQuadraticCombination g (metricRm04 g) x) -
      onPair J x u v (ricciDrift g x) + 2 * c * rate g x u v := by
  have he := (((weight_time F ht x u v).pow 2).const_mul c).sub (pair_evolution F J ht x u v)
  have hs : ∀ᶠ s in 𝓝[<] t, s ∈ Icc a t := by
    have h1 : ∀ᶠ s in 𝓝[<] t, a < s := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)
    have h2 : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
    filter_upwards [h1,h2] with s h₁ h₂
    exact ⟨h₁.le,h₂.le⟩
  have h := deriv_nonpos_of_eventually_le_left he.differentiableAt (by
    filter_upwards [hs] with s hh
    simp only [Pi.sub_apply, Pi.pow_apply]
    rw [hw,hm,one_pow,mul_one,sub_self]
    exact sub_nonneg.mpr (hp s hh))
  rw [he.deriv,hw] at h
  dsimp only
  norm_num at h
  linarith only [h]

end AncientKRF.TwoPlanes
end
