import KRFRank.WeightedFrame
import KRFRank.SectionValue

/-! # Nonnegative curvature reaction at a maximum of the sectional test -/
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

variable {a b : ℝ}


theorem weighted_reaction_nonneg (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4)
    (he : Adapted g J x ![u,J x u,v,J x v])
    (hp : ∀ y z, 0 ≤ difference (paperRm g x) (J x) y z) (a b : ℝ) :
    0 ≤ onPair J x (a • u) (b • v) (curvatureQuadraticCombination g (metricRm04 g) x) := by
  obtain ⟨e,he'⟩ := he.basis hd
  have ho : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0 := by
    rw [he']
    exact he.orth
  have h := hk.identities x
  have hm := h.pencil_minor (paperRm_smul g x) (h.section_of_difference hp) u v
  unfold onPair
  rw [pair_scale _ a a u u,pair_scale _ b b v v,pair_scale _ a b u v,
    pair_combination g x e ho,pair_combination g x e ho,
    pair_combination g x e ho,he']
  have heq := h.reaction4_difference u v (a^2) (b^2)
  rw [← sq (a^2),← sq (b^2),show 2 * (a^2 * b^2 * reaction4 (paperRm g x)
    ![u,J x u,v,J x v] u (J x u) v (J x v)) = 2*a^2*b^2 *
    reaction4 (paperRm g x) ![u,J x u,v,J x v] u (J x u) v (J x v) by ring,heq]
  positivity

theorem value_reaction (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4)
    (hp : ∀ y z, 0 ≤ difference (paperRm g x) (J x) y z) {c : ℝ}
    (hc : 0 < c) (hw : weight g x u v = 1) (hm : testValue g J x u v = c)
    (hb : ∀ y z, testValue g J x y z ≤ c * weight g x y z ^ 2) :
    0 ≤ onPair J x u v (curvatureQuadraticCombination g (metricRm04 g) x) := by
  have hn : 0 < weight g x u v := hw.symm ▸ zero_lt_one
  obtain ⟨y,z,he,a,b,rfl,rfl⟩ :=
    weighted_frame hk hd hn (value_orth hk hc hw hm hb) (value_orth_J hk hc hw hm hb)
  exact weighted_reaction_nonneg hk hd he hp a b

end AncientKRF.TwoPlanes
end
