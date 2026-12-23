import KRFRank.NullRigid

/-! # A zero real sectional curvature gives a product tensor at that point -/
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


theorem product_of_section (hk : IsKahler g J) (hb : BKAt g J x)
    (hd : Module.finrank ℝ E = 4) (hp : ∀ y z, 0 ≤ difference (paperRm g x) (J x) y z)
    (hr : NullReaction g J x)
    (he : Adapted g J x ![u,J x u,v,J x v]) (hz : paperRm g x u v u v = 0) :
    ∃ e, ProductAt g J x e := by
  have hu : g.inner x u u = 1 := he.orth 0 0
  have hv : g.inner x (J x v) (J x v) = 1 := he.orth 3 3
  have ho : g.inner x u (J x v) = 0 := he.orth 0 3
  have hi : g.inner x u v = 0 := he.orth 0 2
  have hi' : g.inner x u (J x (J x v)) = 0 := by rw [hk.square,map_neg,hi,neg_zero]
  obtain ⟨h₁,h₂⟩ := opposite_orth hk (hu.trans hv.symm) hi'
  obtain ⟨ha,hb'⟩ := opposite_length g hu hv ho
  refine product_of_equal_zero hk hb hd hp hr (show 0 < g.inner x (u+J x v) (u+J x v) by rw [ha]; norm_num)
    (ha.trans hb'.symm) h₁ h₂ ?_
  rw [(hk.identities x).difference_section,hz,mul_zero]

theorem product_of_weighted_zero (hk : IsKahler g J) (hb : BKAt g J x)
    (hd : Module.finrank ℝ E = 4) (hp : ∀ y z, 0 ≤ difference (paperRm g x) (J x) y z)
    (hr : NullReaction g J x) (hw : 0 < weight g x u v)
    (ho : g.inner x u v = 0) (hi : g.inner x u (J x v) = 0)
    (hz : difference (paperRm g x) (J x) u v = 0) :
    ∃ e, ProductAt g J x e := by
  obtain ⟨y,z,he,a,b,ha,hb'⟩ := weighted_frame hk hd hw ho hi
  have hq := hr _ _ hw hz
  rw [← ha,← hb'] at hw hq
  rw [weight_adapted he] at hw
  have hm := minor_contact hk hd he hp hw hq
  obtain ⟨w,hw',hs,_⟩ := section_of_minor hk he hm
  exact product_of_section hk hb hd hp hr hw' hs

theorem product_of_sectional_zero (hk : IsKahler g J) (hb : BKAt g J x)
    (hd : Module.finrank ℝ E = 4) (hp : ∀ y z, 0 ≤ difference (paperRm g x) (J x) y z)
    (hr : NullReaction g J x)
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1) (ho : g.inner x u v = 0)
    (hz : paperRm g x u v u v = 0) :
    ∃ e, ProductAt g J x e := by
  have hv' := (hk.orthogonal x v v).trans hv
  have hi : g.inner x u (J x (J x v)) = 0 := by rw [hk.square,map_neg,ho,neg_zero]
  obtain ⟨h₁,h₂⟩ := opposite_orth hk (hu.trans hv'.symm) hi
  refine product_of_weighted_zero hk hb hd hp hr ?_ h₁ h₂ ?_
  · unfold weight
    simp only [map_add,map_sub,add_apply,sub_apply,hu,hv']
    linarith
  rw [(hk.identities x).difference_section,hz,mul_zero]

end AncientKRF.TwoPlanes
end
