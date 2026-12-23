import KRFRank.PlaneFrame
import KRFSphere.FieldMixed

/-! # A pointwise product formula for the complete curvature tensor in real dimension four -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF.TwoPlanes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 900000

variable {x : M} {e : Fin 4 → TangentSpace I x}

open Sphere.Ray

def area (g : SmoothRiemannianMetric I M) (x : M)
    (a b z w : TangentSpace I x) : ℝ :=
  g.inner x a z * g.inner x b w - g.inner x b z * g.inner x a w

/-- At a point the two complex lines give the two rank-one summands of
the curvature operator. This definition involves no choice of local frame. -/
structure ProductAt (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    (x : M) (e : Fin 4 → TangentSpace I x) : Prop extends Adapted g J x e where
  formula : ∀ a b c d : TangentSpace I x,
    paperRm g x a b c d =
      area g x (e 0) (e 1) a b * area g x (e 0) (e 1) c d *
        bisec (paperRm g x) (J x) (e 0) (e 0) +
      area g x (e 2) (e 3) a b * area g x (e 2) (e 3) c d *
        bisec (paperRm g x) (J x) (e 2) (e 2)

theorem product_of_frame (hk : IsKahler g J) (hb : BKAt g J x)
    (hd : Module.finrank ℝ E = 4) (h : Adapted g J x e)
    (hz : RealNull (paperRm g x) (J x) (e 0) (e 2)) : ProductAt g J x e := by
  have k := hk.identities x
  have he := k.expand_four_of_real_null (paperRm_smul g x)
    ((complexBK_iff k).mp hb) hz.1 hz.2.1 hz.2.2
  refine ⟨h,?_⟩
  intro a b c d
  have eq := he
    (g.inner x (e 0) a) (g.inner x (e 1) a) (g.inner x (e 2) a) (g.inner x (e 3) a)
    (g.inner x (e 0) b) (g.inner x (e 1) b) (g.inner x (e 2) b) (g.inner x (e 3) b)
    (g.inner x (e 0) c) (g.inner x (e 1) c) (g.inner x (e 2) c) (g.inner x (e 3) c)
    (g.inner x (e 0) d) (g.inner x (e 1) d) (g.inner x (e 2) d) (g.inner x (e 3) d)
  simp only [← h.first,← h.second,h.coordinates hd] at eq
  exact eq

theorem product_of_null (hk : IsKahler g J) (hb : BKAt g J x)
    (hd : Module.finrank ℝ E = 4) {u v : TangentSpace I x}
    (hu : g.inner x u u = 1) (hv : v ≠ 0)
    (ho : g.inner x u v = 0) (ho' : g.inner x u (J x v) = 0)
    (hz : RealNull (paperRm g x) (J x) u v) :
    ∃ e, ProductAt g J x e ∧ e 0 = u ∧ ∃ s : ℝ, 0 < s ∧ e 2 = s • v := by
  let r := Real.sqrt (g.inner x v v)
  have hr : 0 < r := Real.sqrt_pos.mpr (g.pos _ v hv)
  have he : r^2 = g.inner x v v := Real.sq_sqrt (g.pos _ v hv).le
  let w := r⁻¹ • v
  have hw : g.inner x w w = 1 := by
    simp only [w,map_smul,smul_apply,smul_eq_mul,← he]
    field_simp
  have hw₁ : g.inner x u w = 0 := by simp [w,ho]
  have hw₂ : g.inner x u (J x w) = 0 := by simp [w,ho']
  have hf := adapted hk hu hw hw₁ hw₂
  refine ⟨_,product_of_frame hk hb hd hf ?_,rfl,r⁻¹,inv_pos.mpr hr,rfl⟩
  change RealNull (paperRm g x) (J x) u w
  have k := hk.identities x
  have hsm := k.smul_second (paperRm_smul g x)
  unfold RealNull w
  rw [k.b_symm,k.bisec_smul (paperRm_smul g x),k.b_symm v u,hz.1,
    hsm,k.pair u v,hsm,hz.2.1,map_smul,hsm,k.pair u v,hsm,k.pair u (J x v),hz.2.2]
  simp

theorem ProductAt.sectional_nonneg (h : ProductAt g J x e)
    (hk : IsKahler g J) (hb : BKAt g J x) (a b : TangentSpace I x) :
    0 ≤ paperRm g x a b a b := by
  have hn := (complexBK_iff (hk.identities x)).mp hb
  rw [h.formula]
  exact add_nonneg (mul_nonneg (mul_self_nonneg _) (hn _ _))
    (mul_nonneg (mul_self_nonneg _) (hn _ _))

end AncientKRF.TwoPlanes
end
