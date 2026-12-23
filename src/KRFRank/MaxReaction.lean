import KRFRank.LineGap
import KRFRank.RowSquare
import KRFRank.AxialReaction

/-! # The sharp reaction estimate and the null space in the equality case -/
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
local notation "Qrow" => lineReaction (paperRm g x) (J x) e u
variable (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
include he

theorem transverse_equality (hc : 0 < c)
    (ho : g.inner x u v = 0) (hj : g.inner x (J x u) v = 0)
    (heq : Qrow v = c/2 * U v v) :
    (∀ w, paperRm g x u v u w = paperRm g x u (J x v) u (J x w)) ∧
    ∃ w, U w w = 0 ∧ g.inner x u w = 0 ∧ g.inner x (J x u) w = 0 ∧
      ∀ t, U v t = c/2 * g.inner x v t - g.inner x w t := by
  obtain ⟨h₁,h₂⟩ := (h.kahler.identities x).line_square_gap (paperRm_smul g x) e u v
  obtain ⟨h₃,h₄⟩ := h.row_square he hc ho hj
  have ht := h₃.antisymm (heq.ge.trans h₁)
  exact ⟨h₂ (heq.trans ht.symm),h₄ ht⟩

variable {i j : Fin (Module.finrank ℝ E)} (hi : e i = u) (hj : e j = J x u)
include i j hi hj

theorem reaction_le (hc : 0 < c) (a : Fin Rk) :
    Qrow (e a) ≤ c/2 * U (e a) (e a) := by
  by_cases ha : i = a
  · rw [← ha,hi,h.self_reaction he]
  by_cases hb : j = a
  · rw [← hb,hj,h.rotate_reaction he]
  have h₁ : g.inner x u (e a) = 0 := by rw [← hi,he]; simp [ha]
  have h₂ : g.inner x (J x u) (e a) = 0 := by rw [← hj,he]; simp [hb]
  exact ((h.kahler.identities x).line_square_gap (paperRm_smul g x) e u (e a)).1.trans
    (h.row_square he hc h₁ h₂).1

theorem saturated (hc : 0 < c)
    (hl : c * ricciTensor g x u u ≤
      curvatureQuadraticCombination g (metricRm04 g) x (vec4 u (J x u) u (J x u))) (a : Fin Rk) :
    Qrow (e a) = c/2 * U (e a) (e a) := by
  let d (s : Fin Rk) := c/2 * U (e s) (e s) - Qrow (e s)
  have hn (s) : 0 ≤ d s := sub_nonneg.mpr (h.reaction_le he hi hj hc s)
  have heq : ∑ s, d s = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun s _ => hn s)
    unfold d
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum,bisectionRow_diag,
      bisectional_trace h.kahler he,← hol_reaction_sum h.kahler he]
    linarith only [hl]
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hn s)).mp heq a
    (Finset.mem_univ a))).symm

end MaxLine

end AncientKRF.TwoPlanes
end
