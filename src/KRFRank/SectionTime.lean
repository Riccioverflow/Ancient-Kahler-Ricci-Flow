import KRFRank.SectionDrift

/-! # Time comparison at a maximum with a varying scalar barrier -/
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


theorem value_time (hk : F.Kahler J) (ht : t < 0) (ha : a < t)
    {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d t) (hc : 0 < c-f t)
    (hw : weight (F.S.metric t) x u v = 1)
    (hm : testValue (F.S.metric t) J x u v = c-f t)
    (hp : ∀ s ∈ Icc a t, ∀ y z, testValue (F.S.metric s) J x y z ≤
      (c-f s) * weight (F.S.metric s) x y z ^ 2) :
    let g := F.S.metric t
    0 ≤ onPair J x u v (roughLap0SField g (metricRm04 g) x) -
      2 * onPair J x u v (curvatureQuadraticCombination g (metricRm04 g) x) + d := by
  have h := hk t ht.le
  have hb := hp t ⟨ha.le,le_rfl⟩
  have hq := overlap_time F ht (value_orth h hc hw hm hb) (value_orth_J h hc hw hm hb)
  have hw' := (weight_time F ht x u v).pow 2
  have he := ((hf.const_sub c).mul hw').sub ((pair_evolution F J ht x u v).add
    (hw'.sub (hq.const_mul 4)))
  have hs : ∀ᶠ s in 𝓝[<] t, s ∈ Icc a t := by
    have h1 : ∀ᶠ s in 𝓝[<] t, a < s := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)
    have h2 : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
    filter_upwards [h1,h2] with s h₁ h₂
    exact ⟨h₁.le,h₂.le⟩
  have hi := deriv_nonpos_of_eventually_le_left he.differentiableAt (by
    filter_upwards [hs] with s hh
    change (c-f t) * weight (F.S.metric t) x u v ^ 2 - testValue (F.S.metric t) J x u v ≤
      (c-f s) * weight (F.S.metric s) x u v ^ 2 - testValue (F.S.metric s) J x u v
    rw [hw,hm,one_pow,mul_one,sub_self]
    exact sub_nonneg.mpr (hp s hh u v))
  rw [he.deriv,value_drift h hc hw hm hb] at hi
  simp only [Pi.pow_apply,hw,one_pow] at hi
  dsimp only
  norm_num at hi
  linarith only [hi]

end AncientKRF.TwoPlanes
end
