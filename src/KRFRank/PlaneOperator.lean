import KRFRank.PlaneProduct
import DifferentialGeometry.Geometry.Curvature.Algebraic.CurvatureOperatorConeMetric

/-! # The curvature operator as a sum of two squares on arbitrary real bivectors -/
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

theorem product_of_null_pair (hk : IsKahler g J) (hb : BKAt g J x)
    (hd : Module.finrank ℝ E = 4) {u v : TangentSpace I x}
    (hu : u ≠ 0) (hv : v ≠ 0) (ho : g.inner x u v = 0) (ho' : g.inner x u (J x v) = 0)
    (hz : RealNull (paperRm g x) (J x) u v) :
    ∃ e, ProductAt g J x e := by
  let r := Real.sqrt (g.inner x u u)
  have hr : 0 < r := Real.sqrt_pos.mpr (g.pos _ u hu)
  have he : r^2 = g.inner x u u := Real.sq_sqrt (g.pos _ u hu).le
  let w := r⁻¹ • u
  have hw : g.inner x w w = 1 := by
    simp only [w,map_smul,smul_apply,smul_eq_mul,← he]
    field_simp
  have hw₁ : g.inner x w v = 0 := by simp [w,ho]
  have hw₂ : g.inner x w (J x v) = 0 := by simp [w,ho']
  have hw₃ : RealNull (paperRm g x) (J x) w v := by
    have k := hk.identities x
    unfold RealNull w
    rw [k.bisec_smul (paperRm_smul g x),hz.1,paperRm_smul,k.pair u v,paperRm_smul,hz.2.1,
      paperRm_smul,k.pair u v,paperRm_smul,k.pair u (J x v),hz.2.2]
    simp
  obtain ⟨e,h,_,_⟩ := product_of_null hk hb hd hw hv hw₁ hw₂ hw₃
  exact ⟨e,h⟩

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
theorem ProductAt.bivector (h : ProductAt g J x e) (n : ℕ) (a : Fin n → ℝ)
    (v w : Fin n → TangentSpace I x) :
    (∑ i, ∑ j, a i * a j * metricRm04StandardAt g x (v i) (w i) (w j) (v j)) =
      (∑ i, a i * area g x (e 0) (e 1) (v i) (w i))^2 *
        bisec (paperRm g x) (J x) (e 0) (e 0) +
      (∑ i, a i * area g x (e 2) (e 3) (v i) (w i))^2 *
        bisec (paperRm g x) (J x) (e 2) (e 2) := by
  have ha (i j : Fin n) : a i * a j * metricRm04StandardAt g x (v i) (w i) (w j) (v j) =
      (a i * area g x (e 0) (e 1) (v i) (w i)) *
        (a j * area g x (e 0) (e 1) (v j) (w j)) * bisec (paperRm g x) (J x) (e 0) (e 0) +
      (a i * area g x (e 2) (e 3) (v i) (w i)) *
        (a j * area g x (e 2) (e 3) (v j) (w j)) * bisec (paperRm g x) (J x) (e 2) (e 2) := by
    rw [show metricRm04StandardAt g x (v i) (w i) (w j) (v j) =
      -paperRm g x (v i) (w i) (w j) (v j) by simp [paperRm],h.formula]
    unfold area
    ring
  simp_rw [ha,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_mul,sq]

theorem ProductAt.operator_nonneg (h : ProductAt g J x e)
    (hk : IsKahler g J) (hb : BKAt g J x) :
    metricAlgebraicCurvatureTensorAt g x ∈ algebraicCurvatureOperatorNonnegativeCone (I := I) := by
  rw [metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff]
  intro n a v w
  rw [h.bivector]
  have hn := (complexBK_iff (hk.identities x)).mp hb
  exact add_nonneg (mul_nonneg (sq_nonneg _) (hn _ _)) (mul_nonneg (sq_nonneg _) (hn _ _))

end AncientKRF.TwoPlanes
end
