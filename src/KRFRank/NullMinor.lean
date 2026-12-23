import KRFRank.SectionPencil
import KRFRank.PairTest
import KRFRank.PairBasis

/-! # The mixed two-by-two minor vanishes at a null contact -/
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


omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E]
    [FiniteDimensional ℝ E] in
theorem weight_adapted (he : Adapted g J x ![u,J x u,v,J x v]) (a b : ℝ) :
    weight g x (a • u) (b • v) = a^2 + b^2 := by
  have hu : g.inner x u u = 1 := he.orth 0 0
  have hv : g.inner x v v = 1 := he.orth 2 2
  simp only [weight,map_smul,smul_apply,smul_eq_mul,hu,hv]
  ring

theorem minor_contact (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4)
    (he : Adapted g J x ![u,J x u,v,J x v])
    (hp : ∀ y z, 0 ≤ difference (paperRm g x) (J x) y z) (hab : 0 < a^2 + b^2)
    (hq : onPair J x (a • u) (b • v)
      (curvatureQuadraticCombination g (metricRm04 g) x) ≤ 0) :
    minor (paperRm g x) (J x) u v = 0 := by
  obtain ⟨e,he'⟩ := he.basis hd
  have ho : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0 := by
    rw [he']
    exact he.orth
  have h := hk.identities x
  have hm := h.pencil_minor (paperRm_smul g x) (h.section_of_difference hp) u v
  refine le_antisymm ?_ hm
  unfold onPair at hq
  rw [pair_scale _ a a u u,pair_scale _ b b v v,pair_scale _ a b u v,
    pair_combination g x e ho,pair_combination g x e ho,
    pair_combination g x e ho,he'] at hq
  have heq := h.reaction4_difference u v (a^2) (b^2)
  rw [← sq (a^2),← sq (b^2),show 2 * (a^2 * b^2 * reaction4 (paperRm g x)
    ![u,J x u,v,J x v] u (J x u) v (J x v)) = 2*a^2*b^2 *
    reaction4 (paperRm g x) ![u,J x u,v,J x v] u (J x u) v (J x v) by ring,heq] at hq
  refine nonpos_of_mul_nonpos_right ?_ (show 0 < 4*(a^2+b^2)^2 by positivity)
  exact le_trans (le_add_of_nonneg_left (by positivity)) hq

end AncientKRF.TwoPlanes
end
