import KRFRank.LineContact
import KRFRank.LineGap

/-! # A transverse row estimate with an error in the vertical derivatives -/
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

variable {η : ℝ}
namespace LineContact
variable (h : LineContact g J u c η)
include h
local notation "U" => bisectionRow (IsKahler.identities (LineContact.kahler h) x) (paperRm_smul g x) u

theorem rotated_mixed_sq (hv : g.inner x v v = 1) (hj : g.inner x (J x u) v = 0) :
    U (J x u) v ^ 2 ≤ η^2 := by
  rw [bisectionRow_J,neg_sq]
  exact h.mixed_sq ((h.kahler.orthogonal x v v).trans hv) (h.transverse_J hj)

theorem row_cauchy (y : TangentSpace I x) : U v y ^ 2 ≤ U v v * U y y := by
  have k := h.kahler.identities x
  have he := k.bisec_cauchy (paperRm_smul g x) h.bk v y u
  rw [k.pair v (J x y),k.b_symm v u,k.b_symm y u] at he
  exact he

theorem row_projection (z : TangentSpace I x) (hz : ∀ w, U v w = g.inner x z w) :
    g.inner x z z ≤ (c/2 + η/4)*U v v + U v u ^ 2 + U v (J x u) ^ 2 := by
  let a := U v u
  let b := U v (J x u)
  let y := z - a • u - b • J x u
  have ht := line_orth h.kahler u
  have hs : g.inner x (J x u) u = 0 := (g.symm _ _ _).trans ht
  have hj : g.inner x (J x u) (J x u) = 1 := (h.kahler.orthogonal _ _ _).trans h.unit
  have hy : g.inner x u y = 0 := by
    simp only [y,map_sub,map_smul,smul_eq_mul,h.unit,ht,g.symm x u z,← hz,a]
    ring
  have hy' : g.inner x (J x u) y = 0 := by
    simp only [y,map_sub,map_smul,smul_eq_mul,hj,hs,g.symm x (J x u) z,← hz,b]
    ring
  have he : g.inner x y y = U v y := by
    change g.inner x y (z - a • u - b • J x u) = _
    rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      g.symm x y u,g.symm x y (J x u),hy,hy',g.symm x y z,hz]
    ring
  have h₀ : 0 ≤ U v v := h.bk u v
  have h₁ : 0 ≤ c := h.value ▸ h.bk u u
  have h₂ : 0 ≤ η := h.nonneg
  have h₃ : U v y ≤ (c/2+η/4)*U v v := by
    rcases le_or_gt (U v y) 0 with hn | hn
    · exact hn.trans (by positivity)
    apply le_of_mul_le_mul_right _ hn
    have he' := h.transverse hy hy'
    rw [he] at he'
    linarith only [(h.row_cauchy (v := v) y).trans (mul_le_mul_of_nonneg_left he' h₀)]
  simp only [y,map_sub,map_smul,smul_eq_mul,a,b,hz z] at h₃
  linarith only [h₃]

theorem transverse_row (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hv : g.inner x v v = 1) (ho : g.inner x u v = 0) (hj : g.inner x (J x u) v = 0) :
    lineReaction (paperRm g x) (J x) e u v ≤ (c/2+η/4)*U v v + 2*η^2 := by
  obtain ⟨z,hz,hz'⟩ := orth_represent he (U v)
  have ht := h.row_projection z hz
  rw [hz',bisectionRow_symm _ _ u v u,bisectionRow_symm _ _ u v (J x u)] at ht
  apply ((h.kahler.identities x).line_square_gap (paperRm_smul g x) e u v).1.trans
  linarith only [ht,h.mixed_sq hv ho,h.rotated_mixed_sq hv hj]

end LineContact

end AncientKRF.TwoPlanes
end
