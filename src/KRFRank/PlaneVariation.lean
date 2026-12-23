import KRFRank.ProductParallel

/-! # Resolving the first variation of sectional curvature in the two planes -/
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
open Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1700000

variable {x : M} {e : Fin 4 → TangentSpace I x}

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
set_option backward.isDefEq.respectTransparency false


theorem Adapted.dRm_slot0 (he : Adapted g J x e) (hd : Module.finrank ℝ E = 4)
    (u a b z w : TangentSpace I x) :
    dRm g x u a b z w = ∑ i, g.inner x (e i) u * dRm g x (e i) a b z w := by
  let T := metricNabla0S g (metricRm04 g) x
  let m := vec5 (I := I) u a b z w
  have hup (r : TangentSpace I x) :
      Function.update m 0 r = vec5 (I := I) r a b z w := by
    funext j
    fin_cases j <;> rfl
  let L : TangentSpace I x →ₗ[ℝ] ℝ :=
    { toFun := fun r => T (Function.update m 0 r)
      map_add' := fun p q => T.map_update_add m 0 p q
      map_smul' := fun c p => T.map_update_smul m 0 c p }
  have hm : L u = ∑ i, g.inner x (e i) u * L (e i) := by
    have h := congrArg L (he.coordinates hd u)
    rw [Fin.sum_univ_four]
    simpa only [map_add,map_smul,smul_eq_mul] using h.symm
  simp only [dRm_eq_vec]
  simpa only [L,LinearMap.coe_mk,AddHom.coe_mk,hup,T] using hm

theorem Adapted.dRm_slot1 (he : Adapted g J x e) (hd : Module.finrank ℝ E = 4)
    (u a b z w : TangentSpace I x) :
    dRm g x u a b z w = ∑ i, g.inner x (e i) a * dRm g x u (e i) b z w := by
  let T := metricNabla0S g (metricRm04 g) x
  let m := vec5 (I := I) u a b z w
  have hup (r : TangentSpace I x) :
      Function.update m 1 r = vec5 (I := I) u r b z w := by
    funext j
    fin_cases j <;> rfl
  let L : TangentSpace I x →ₗ[ℝ] ℝ :=
    { toFun := fun r => T (Function.update m 1 r)
      map_add' := fun p q => T.map_update_add m 1 p q
      map_smul' := fun c p => T.map_update_smul m 1 c p }
  have hm : L a = ∑ i, g.inner x (e i) a * L (e i) := by
    have h := congrArg L (he.coordinates hd a)
    rw [Fin.sum_univ_four]
    simpa only [map_add,map_smul,smul_eq_mul] using h.symm
  simp only [dRm_eq_vec]
  simpa only [L,LinearMap.coe_mk,AddHom.coe_mk,hup,T] using hm

theorem VanishingMixed.cross (h : VanishingMixed g x e) (he : Adapted g J x e)
    (hd : Module.finrank ℝ E = 4) (u : TangentSpace I x) :
    dRm g x u (e 0) (e 1) (e 2) (e 3) = 0 := by
  rw [he.dRm_slot0 hd]
  apply Finset.sum_eq_zero
  intro i _
  cases hi : firstPlane i
  · have hh : firstPlane i ≠ firstPlane 0 := by rw [hi]; decide
    rw [h.transverse he hh,mul_zero]
  · have hh : firstPlane i ≠ firstPlane 2 := by rw [hi]; decide
    rw [dRm_pair,h.transverse he hh,mul_zero]

theorem VanishingMixed.bivector (h : VanishingMixed g x e) (he : Adapted g J x e)
    (hd : Module.finrank ℝ E = 4) (u a b z w : TangentSpace I x) :
    dRm g x u a b z w =
      area g x (e 0) (e 1) a b * dRm g x u (e 0) (e 1) z w +
      area g x (e 2) (e 3) a b * dRm g x u (e 2) (e 3) z w := by
  have hh (i) : dRm g x u (e i) b z w =
      -(g.inner x (e (partner i)) b * dRm g x u (e (partner i)) (e i) z w) := by
    rw [dRm_skew,he.dRm_slot1 hd,Finset.sum_eq_single (partner i)]
    · intro j _ hj
      rw [h.other he hj,mul_zero]
    simp
  rw [he.dRm_slot1 hd,Fin.sum_univ_four,hh,hh,hh,hh]
  norm_num [partner,area]
  rw [dRm_skew g x u (e 1) (e 0),dRm_skew g x u (e 3) (e 2)]
  ring

theorem VanishingMixed.formula (h : VanishingMixed g x e) (he : Adapted g J x e)
    (hd : Module.finrank ℝ E = 4) (u a b z w : TangentSpace I x) :
    -dRm g x u a b z w =
      area g x (e 0) (e 1) a b * area g x (e 0) (e 1) z w * dRic g x u (e 0) (e 0) +
      area g x (e 2) (e 3) a b * area g x (e 2) (e 3) z w * dRic g x u (e 2) (e 2) := by
  have h₀ : dRic g x u (e 0) (e 0) = -dRm g x u (e 0) (e 1) (e 0) (e 1) := by
    rw [h.single he hd,dRm_skew]
    rfl
  have h₂ : dRic g x u (e 2) (e 2) = -dRm g x u (e 2) (e 3) (e 2) (e 3) := by
    rw [h.single he hd,dRm_skew]
    rfl
  rw [h.bivector he hd,dRm_pair,dRm_pair g x u (e 2) (e 3),
    h.bivector he hd u z w,h.bivector he hd u z w,
    dRm_pair g x u (e 2) (e 3) (e 0),h.cross he hd,h₀,h₂]
  ring

end AncientKRF.TwoPlanes
end
