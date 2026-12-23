import KRFRank.PairBasis
import KRFRank.HolFrame

/-! # Positive sectional curvature on planes detected by the Ricci tensor -/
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


def RicciPlane (g : SmoothRiemannianMetric I M) (x : M) (u v : TangentSpace I x) : Prop :=
  0 < ricciTensor g x u u * ricciTensor g x v v - (ricciTensor g x u v)^2

omit [I.Boundaryless] [CompleteSpace E] in
theorem RicciPlane.independent (h : RicciPlane g x u v) :
    u ≠ 0 ∧ ∀ r : ℝ, v ≠ r • u := by
  unfold RicciPlane at h
  constructor
  · rintro rfl
    simp at h
  intro r hv
  rw [hv] at h
  simp only [map_smul,smul_apply,smul_eq_mul] at h
  linarith only [h]

theorem RicciPlane.section (h : RicciPlane g x u v) (hk : IsKahler g J)
    (hp : ∀ y z, g.inner x y y = 1 → g.inner x z z = 1 → g.inner x y z = 0 →
      0 < paperRm g x y z y z) : 0 < paperRm g x u v u v := by
  obtain ⟨hu,hv⟩ := h.independent
  obtain ⟨a,ha,hu'⟩ := unit_scale hu g
  let y := a • u
  let b := -g.inner x y v
  let z := v + b • y
  have hz : z ≠ 0 := by
    intro he
    have hf := eq_neg_of_add_eq_zero_left he
    apply hv (-(b*a))
    rw [neg_smul,mul_smul]
    exact hf
  have ho : g.inner x y z = 0 := by
    have hh : g.inner x y y = 1 := hu'
    simp [z,map_add,map_smul,hh,b]
  obtain ⟨c,hc,hz'⟩ := unit_scale hz g
  have hi := hp y (c • z) hu' hz' (by simp [ho])
  have k := hk.identities x
  have hs := k.smul_second (paperRm_smul g x)
  have he (w : TangentSpace I x) : paperRm g x y y y w = 0 := by
    linarith only [k.skew y y y w]
  rw [hs,k.pair y z y (c • z),hs] at hi
  have ht : paperRm g x y z y z = paperRm g x y v y v := by
    unfold z
    rw [k.add₂,hs,he,k.pair y v,k.add₂,hs,he]
    ring
  rw [ht] at hi
  have hy : 0 < paperRm g x y v y v := pos_of_mul_pos_right
    (pos_of_mul_pos_right hi hc.le) hc.le
  unfold y at hy
  rw [paperRm_smul,k.pair u v,paperRm_smul] at hy
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hy ha.le) ha.le

theorem ricci_plane_or_rotate (hk : IsKahler g J) (hb : BKAt g J x)
    (hu : 0 < ricciTensor g x u u) (hv : 0 < ricciTensor g x v v) :
    RicciPlane g x u v ∨ RicciPlane g x u (J x v) := by
  let a := ricciTensor g x u v
  let b := ricciTensor g x u (J x v)
  have h₁ : ricciTensor g x v (J x v) = 0 := by
    have hh := hk.ricci_J x v (J x v)
    rw [hk.square,map_neg,ricciTensor_symm] at hh
    linarith only [hh]
  have h₂ : ricciTensor g x (J x v) v = 0 := (ricciTensor_symm g x _ _).trans h₁
  have hh := hk.ricci_cauchy x hb u (a • v + b • J x v)
  have he : (a^2+b^2)^2 ≤ (ricciTensor g x u u * ricciTensor g x v v) * (a^2+b^2) := by
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,h₁,h₂,hk.ricci_J_diag] at hh
    unfold a b at *
    linarith only [hh]
  unfold RicciPlane
  rw [hk.ricci_J_diag]
  by_contra! hn
  have h₃ : ricciTensor g x u u * ricciTensor g x v v < a^2+b^2 := by
    unfold a b
    linarith only [hn.1,hn.2,mul_pos hu hv]
  have h₄ := mul_lt_mul_of_pos_right h₃ ((mul_pos hu hv).trans h₃)
  linarith only [he,h₄]

end AncientKRF.TwoPlanes
end
