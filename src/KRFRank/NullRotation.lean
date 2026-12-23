import KRFRank.SectionPencil
import KRFRank.PairBasis
import KRFHarnack.Frame

/-! # Rotating a null mixed section to orthogonal complex lines -/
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
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}

variable {a b : ℝ}


omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem self_J_orth (hk : IsKahler g J) (x : M) (u : TangentSpace I x) :
    g.inner x u (J x u) = 0 := by
  linarith only [Harnack.kahler_skew hk x u u,g.symm x u (J x u)]

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem opposite_orth (hk : IsKahler g J)
    (hu : g.inner x u u = g.inner x v v) (ho : g.inner x u (J x v) = 0) :
    g.inner x (u+v) (u-v) = 0 ∧ g.inner x (u+v) (J x (u-v)) = 0 := by
  have hj : g.inner x v (J x u) = 0 := by
    rw [g.symm,Harnack.kahler_skew hk,ho,neg_zero]
  simp only [map_sub,map_add,add_apply,hu,g.symm x v u,self_J_orth hk,ho,hj]
  constructor <;> ring

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem opposite_length (g : SmoothRiemannianMetric I M)
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1) (ho : g.inner x u v = 0) :
    g.inner x (u+v) (u+v) = 2 ∧ g.inner x (u-v) (u-v) = 2 := by
  norm_num [map_sub,map_add,sub_apply,add_apply,hu,hv,g.symm x v u,ho]

theorem section_of_minor (hk : IsKahler g J) (he : Adapted g J x ![u,J x u,v,J x v])
    (hm : minor (paperRm g x) (J x) u v = 0) :
    ∃ w, Adapted g J x ![u,J x u,w,J x w] ∧ paperRm g x u w u w = 0 ∧
      difference (paperRm g x) (J x) u w = difference (paperRm g x) (J x) u v := by
  have hu : g.inner x u u = 1 := he.orth 0 0
  have hv : g.inner x v v = 1 := he.orth 2 2
  have ho : g.inner x u v = 0 := he.orth 0 2
  have hi : g.inner x u (J x v) = 0 := he.orth 0 3
  have h := hk.identities x
  obtain ⟨a,b,hab,hab'⟩ := h.zero_pencil (paperRm_smul g x) hm
  let w := a • v + b • J x v
  have h₁ : g.inner x w w = a^2+b^2 := by
    simp only [w,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hk.orthogonal,hv,
      g.symm x (J x v) v,self_J_orth hk]
    ring
  have hn : w ≠ 0 := by
    intro hh
    rw [hh,map_zero] at h₁
    exact hab.ne h₁
  obtain ⟨r,_,hr⟩ := unit_scale hn g
  have h₂ : g.inner x u w = 0 := by simp [w,ho,hi]
  have h₃ : g.inner x u (J x w) = 0 := by simp [w,hk.square,ho,hi]
  refine ⟨r • w,adapted hk hu hr (by simp [h₂]) (by simp [h₃]),?_⟩
  have hs := h.smul_second (paperRm_smul g x)
  change paperRm g x u w u w = 0 at hab'
  constructor
  · rw [hs,h.pair u w,hs,hab',mul_zero,mul_zero]
  have hs' : (1:ℝ)^2 = (r*a)^2 + (r*b)^2 := by
    simp only [map_smul,smul_apply,smul_eq_mul,h₁] at hr
    linarith only [hr]
  have hh := h.rotate_difference (paperRm_smul g x) u v 1 (r*a) (r*b) hs'
  rw [← hs',one_smul,one_pow,one_pow,one_mul] at hh
  simpa only [w,smul_add,smul_smul] using hh

end AncientKRF.TwoPlanes
end
