import KRFRank.VerticalPerturb
import KRFRank.LineFrame
import KRFRank.OrthogonalRow

/-! # The bisectional form under a quadratic error at vertical contact -/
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

structure LineContact (g : SmoothRiemannianMetric I M) (J : TangentJ I M) {x : M}
    (u : TangentSpace I x) (c η : ℝ) : Prop where
  kahler : IsKahler g J
  bk : NonnegBK (paperRm g x) (J x)
  unit : g.inner x u u = 1
  value : bisec (paperRm g x) (J x) u u = c
  nonneg : 0 ≤ η
  upper : ∀ v, g.inner x v v = 1 → g.inner x u v = 0 → ∃ p : ℝ, |p| ≤ η ∧
    ∀ᶠ r : ℝ in 𝓝 0, bisec (paperRm g x) (J x) (u+r • v) (u+r • v) ≤
      (c+r*p+r^2*η)*(1+r^2)^2

variable {η : ℝ}
namespace LineContact
variable (h : LineContact g J u c η)
include h
local notation "U" => bisectionRow (IsKahler.identities (LineContact.kahler h) x) (paperRm_smul g x) u

theorem mixed_sq (hv : g.inner x v v = 1) (ho : g.inner x u v = 0) : U u v ^ 2 ≤ η^2 := by
  obtain ⟨p,hp,ht⟩ := h.upper v hv ho
  rw [← h.value] at ht
  have he := (h.kahler.identities x).mixed_perturb (paperRm_smul g x) ht
  rw [← he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at hp
  apply sq_le_sq.mpr
  rw [abs_of_nonneg h.nonneg]
  linarith only [hp,abs_nonneg (U u v)]

omit [BoundarylessManifold I M] [T2Space M] [I.Boundaryless] in
theorem opposite_le (hv : g.inner x v v = 1) (ho : g.inner x u v = 0) :
    ∀ᶠ r : ℝ in 𝓝 0, bisec (paperRm g x) (J x) (u+r • v) (u+r • v) +
    bisec (paperRm g x) (J x) (u-r • v) (u-r • v) ≤ 2 * ((c+r^2*η)*(1+r^2)^2) := by
  obtain ⟨p,_,hp⟩ := h.upper v hv ho
  have hn : Tendsto (fun r : ℝ => -r) (𝓝 0) (𝓝 0) := by simpa using (tendsto_id (x := 𝓝 (0:ℝ))).neg
  filter_upwards [hp,hn.eventually hp] with r hr hr'
  rw [neg_smul,← sub_eq_add_neg] at hr'
  linarith only [hr,hr']

omit [BoundarylessManifold I M] [T2Space M] [I.Boundaryless] in
theorem transverse_J (ho : g.inner x (J x u) v = 0) : g.inner x u (J x v) = 0 := by
  have hk := h.kahler.orthogonal x u (J x v)
  rw [h.kahler.square,map_neg,ho,neg_zero] at hk
  exact hk.symm

theorem transverse_unit (hv : g.inner x v v = 1)
    (ho : g.inner x u v = 0) (hj : g.inner x (J x u) v = 0) :
    U v v ≤ c/2 + η/4 := by
  have k := h.kahler.identities x
  change bisec (paperRm g x) (J x) u v ≤ _
  refine second_perturb (b := bisec (paperRm g x) (J x) v v) ?_
  filter_upwards [h.opposite_le hv ho,
    h.opposite_le ((h.kahler.orthogonal x v v).trans hv) (h.transverse_J hj)] with r h₁ h₂
  have he := k.hol_average u (r • v)
  rw [h.value,k.hol_scale (paperRm_smul g x),k.b_symm u (r • v),
    k.bisec_smul (paperRm_smul g x),k.b_symm v u,map_smul] at he
  linarith only [he,h₁,h₂]

theorem transverse (ho : g.inner x u v = 0) (hj : g.inner x (J x u) v = 0) :
    U v v ≤ (c/2+η/4) * g.inner x v v := by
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
    c/2+η/4 = (c/2+η/4) * (a*(a*g.inner x v v)) := by rw [hv,mul_one]
    _ = _ := by ring

end LineContact

end AncientKRF.TwoPlanes
end
