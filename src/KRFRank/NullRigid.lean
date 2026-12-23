import KRFRank.WeightedFrame
import KRFRank.NullRotation

/-! # A null primitive test forces a product curvature tensor in complex dimension two -/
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


theorem product_of_primitive (hk : IsKahler g J) (hb : BKAt g J x)
    (hd : Module.finrank ℝ E = 4) (hp : ∀ y z, 0 ≤ difference (paperRm g x) (J x) y z)
    (he : Adapted g J x ![u,J x u,v,J x v])
    (hz : difference (paperRm g x) (J x) u v = 0)
    (hm : minor (paperRm g x) (J x) u v = 0) :
    ∃ e, ProductAt g J x e := by
  obtain ⟨w,hw,hs,he'⟩ := section_of_minor hk he hm
  have hu : g.inner x u u = 1 := hw.orth 0 0
  have hv : g.inner x w w = 1 := hw.orth 2 2
  have ho : g.inner x u w = 0 := hw.orth 0 2
  have hi : g.inner x u (J x w) = 0 := hw.orth 0 3
  have ⟨h₁,h₂⟩ := opposite_orth hk (hu.trans hv.symm) hi
  have ⟨ha,hb'⟩ := opposite_length g hu hv ho
  refine product_of_null_pair hk hb hd (by intro hh; simp [hh] at ha)
    (by intro hh; simp [hh] at hb') h₁ h₂ ?_
  · apply real_of_null hk hp
    have k := hk.identities x
    rw [k.opposite]
    rw [hz,difference] at he'
    linarith only [he',hs,k.b_sectional u w]

/-- The consequence of the spacetime minimum test at one point. -/
def NullReaction (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M) : Prop :=
  ∀ u v, 0 < weight g x u v → difference (paperRm g x) (J x) u v = 0 →
    onPair J x u v (curvatureQuadraticCombination g (metricRm04 g) x) ≤ 0

theorem product_of_equal_zero (hk : IsKahler g J) (hb : BKAt g J x)
    (hd : Module.finrank ℝ E = 4) (hp : ∀ y z, 0 ≤ difference (paperRm g x) (J x) y z)
    (hr : NullReaction g J x) (hu : 0 < g.inner x u u)
    (hv : g.inner x u u = g.inner x v v)
    (ho : g.inner x u v = 0) (hi : g.inner x u (J x v) = 0)
    (hz : difference (paperRm g x) (J x) u v = 0) :
    ∃ e, ProductAt g J x e := by
  have hu' : u ≠ 0 := by intro e; simp [e] at hu
  obtain ⟨r,_,h⟩ := unit_scale hu' g
  have hv' : g.inner x (r • v) (r • v) = 1 := by
    simp only [map_smul,smul_apply,smul_eq_mul,← hv] at h ⊢
    exact h
  have he := adapted hk h hv' (by simp [ho]) (by simp [hi])
  have hd' : difference (paperRm g x) (J x) (r • u) (r • v) = 0 := by
    rw [(hk.identities x).difference_smul (paperRm_smul g x)]
    unfold difference at hz
    linear_combination r^4 * hz
  apply product_of_primitive hk hb hd hp he hd'
  refine minor_contact hk hd he hp (show 0 < (1:ℝ)^2 + 1^2 by norm_num) ?_
  rw [one_smul,one_smul]
  exact hr _ _ (by unfold weight; rw [h,hv']; norm_num) hd'

end AncientKRF.TwoPlanes
end
