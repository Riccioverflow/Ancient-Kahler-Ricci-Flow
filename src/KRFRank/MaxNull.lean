import KRFRank.MaxReaction
import KRFRank.TransverseFrame

/-! # Transverse structure at a maximizing line where the reaction is saturated -/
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

namespace MaxLine
variable (h : MaxLine g J u c)
include h
local notation "U" => bisectionRow (IsKahler.identities (MaxLine.kahler h) x) (paperRm_smul g x) u
variable (hc : 0 < c)
  (hl : c * ricciTensor g x u u ≤
    curvatureQuadraticCombination g (metricRm04 g) x (vec4 u (J x u) u (J x u)))
include hc hl

theorem transverse_structure (hv : g.inner x v v = 1)
    (ho : g.inner x u v = 0) (hj : g.inner x (J x u) v = 0) :
    (∀ w, paperRm g x u v u w = paperRm g x u (J x v) u (J x w)) ∧
    ∃ w, U w w = 0 ∧ g.inner x u w = 0 ∧ g.inner x (J x u) w = 0 ∧
      ∀ t, U v t = c/2 * g.inner x v t - g.inner x w t := by
  obtain ⟨f,i,j,a,hf,hi,hj',ha⟩ := through_transverse h.kahler h.unit hv ho hj
  have hs := h.saturated hf hi hj' hc hl a
  rw [ha] at hs
  exact h.transverse_equality hf hc ho hj hs

theorem trace_of_no_null
    (hp : ∀ w, g.inner x u w = 0 → g.inner x (J x u) w = 0 →
      bisec (paperRm g x) (J x) u w = 0 → w = 0) :
    c * ((Rk:ℝ)+2) = 4 * ricciTensor g x u u := by
  obtain ⟨f,i,j,hij,hf,hi,hj⟩ := through_line h.kahler h.unit
  have hd (s : Fin Rk) : bisec (paperRm g x) (J x) u (f s) =
      c/2 + (if s = i then c/2 else 0) + (if s = j then c/2 else 0) := by
    by_cases ha : s = i
    · subst s
      simp only [hi,h.value,ite_true,ite_eq_right hij]
      ring
    by_cases hb : s = j
    · subst s
      simp only [hj,(h.kahler.identities x).b_J_right,h.value,ite_true,ite_eq_right ha]
      ring
    have hv : g.inner x (f s) (f s) = 1 := by simp [hf]
    have ho : g.inner x u (f s) = 0 := by rw [← hi,hf]; simp [Ne.symm ha]
    have ho' : g.inner x (J x u) (f s) = 0 := by rw [← hj,hf]; simp [Ne.symm hb]
    obtain ⟨w,hw,hw₁,hw₂,hm⟩ := (h.transverse_structure hc hl hv ho ho').2
    have h₀ := hp w hw₁ hw₂ hw
    have ht := hm (f s)
    rw [h₀,hv,bisectionRow_diag] at ht
    simpa [ha,hb] using ht
  have ht := bisectional_trace h.kahler hf u
  simp only [hd,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at ht
  linarith only [ht]

end MaxLine

end AncientKRF.TwoPlanes
end
