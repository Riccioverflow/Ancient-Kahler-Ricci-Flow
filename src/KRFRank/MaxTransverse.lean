import KRFRank.MaxLine

/-! # Second variation in complex directions orthogonal to a maximizing line -/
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

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

private theorem second_bound {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (he : ∀ r : ℝ, 4*a + 4*(r^4*d) + 16*(r^2*b) ≤ 4*(a*(1+r^2)^2)) :
    b ≤ a/2 := by
  by_contra! hb
  let r := Real.sqrt ((2*b-a)/(a+1))
  have hp : 0 < 2*b-a := by linarith only [hb]
  have hn : 0 < a+1 := by positivity
  have hr : r^2 = (2*b-a)/(a+1) := Real.sq_sqrt (div_pos hp hn).le
  have hr' : 0 < r^2 := by rw [hr]; exact div_pos hp hn
  have h₁ := (div_eq_iff hn.ne').mp hr.symm
  have h₂ : 4*b ≤ 2*a+r^2*a := by
    apply le_of_mul_le_mul_left _ hr'
    linarith only [he r,mul_nonneg (show 0 ≤ r^4 by positivity) hd]
  linarith only [h₁,h₂,hr',hp]

namespace MaxLine
variable (h : MaxLine g J u c)
include h
local notation "U" => bisectionRow (IsKahler.identities (MaxLine.kahler h) x) (paperRm_smul g x) u

omit [BoundarylessManifold I M] in
theorem opposite_le (hv : g.inner x v v = 1) (ho : g.inner x u v = 0) (r : ℝ) :
    bisec (paperRm g x) (J x) (u+r • v) (u+r • v) +
    bisec (paperRm g x) (J x) (u-r • v) (u-r • v) ≤ 2 * (c*(1+r^2)^2) := by
  have ha := hol_homogeneous h.kahler h.bound (u+r • v)
  have hb := hol_homogeneous h.kahler h.bound (u+(-r) • v)
  rw [pencil_norm h.unit hv ho] at ha
  rw [pencil_norm h.unit hv ho,neg_sq,neg_smul,← sub_eq_add_neg] at hb
  rw [two_mul]
  exact add_le_add ha hb

theorem transverse_unit (hv : g.inner x v v = 1)
    (ho : g.inner x u v = 0) (hj : g.inner x (J x u) v = 0) :
    U v v ≤ c/2 := by
  have k := h.kahler.identities x
  have h₀ : 0 ≤ c := h.value ▸ h.bk u u
  change bisec (paperRm g x) (J x) u v ≤ _
  refine second_bound h₀ (h.bk v v) fun r => ?_
  have he := k.hol_average u (r • v)
  rw [h.value,k.hol_scale (paperRm_smul g x),k.b_symm u (r • v),
    k.bisec_smul (paperRm_smul g x),k.b_symm v u,map_smul] at he
  have h₁ := h.opposite_le hv ho r
  have h₂ := h.opposite_le ((h.kahler.orthogonal x v v).trans hv) (h.transverse_J hj) r
  linarith only [he,h₁,h₂]

theorem transverse (ho : g.inner x u v = 0) (hj : g.inner x (J x u) v = 0) :
    U v v ≤ c/2 * g.inner x v v := by
  by_cases hn : v = 0
  · simp [hn]
  obtain ⟨a,ha,hv⟩ := unit_scale hn g
  have ht := h.transverse_unit hv (by simp [ho]) (by simp [hj])
  have hs : U (a • v) (a • v) = a^2 * U v v := by
    rw [bisectionRow_diag,bisectionRow_diag,(h.kahler.identities x).b_symm u,
      (h.kahler.identities x).bisec_smul (paperRm_smul g x),(h.kahler.identities x).b_symm v]
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  rw [← hs]
  apply ht.trans_eq
  simp only [map_smul,smul_apply,smul_eq_mul] at hv
  calc
    c/2 = c/2 * (a*(a*g.inner x v v)) := by rw [hv,mul_one]
    _ = _ := by ring

end MaxLine

end AncientKRF.TwoPlanes
end
