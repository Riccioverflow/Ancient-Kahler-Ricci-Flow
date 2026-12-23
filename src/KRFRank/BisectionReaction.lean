import KRFRank.PairAverage
import KRFRank.PolarContraction
import KRFRank.OrthogonalRow

/-! # Bisectional reaction in terms of the symmetric block form and the mixed curvature -/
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

local notation "T" => paperRm g x
local notation "j" => J x

omit [BoundarylessManifold I M] in
theorem bisection_reaction (hk : IsKahler g J)
    (he : ∀ i k, g.inner x (e i) (e k) = if i = k then 1 else 0) (u v : TangentSpace I x) :
    2 * curvatureQuadraticCombination g (metricRm04 g) x (vec4 u (j u) v (j v)) =
      (∑ i, ∑ k, (linePart T (j) u u (e i) (e k) * linePart T (j) v v (e i) (e k) -
        antiPart T (j) u v (e i) (e k)^2)) +
      ∑ i, ∑ k, linePart T (j) u v (e i) (e k)^2 := by
  let h := hk.identities x
  let a := paperRm_smul g x
  let A := h.sectionRow a u
  let B := h.sectionRow a v
  let C := h.mixedRow a u v
  let W := h.bisectionRow a v
  have ho := orth_pair_J hk he
  have hh : curvatureQuadraticCombination g (metricRm04 g) x (vec4 u (j u) v (j v)) =
      ∑ i, ∑ k, (A (e i) (e k) * W (e i) (e k) +
        2 * (C (e i) (e k) * C (j (e i)) (j (e k)))) := by
    rw [Sectional.polar_combination g x e he,Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ ((row_average e ho (hk.square x) A B C (e i)).trans ?_)
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [h.moveJ,h.moveJ_last]
      dsimp only [A,B,C,sectionRow,mixedRow,LinearMap.coe_mk,AddHom.coe_mk]
      ring
    refine Finset.sum_congr rfl fun k _ => ?_
    have hw : W (e i) (e k) = B (e i) (e k) + B (j (e i)) (j (e k)) :=
      h.bisectionRow_split a v _ _
    rw [hw]
  have ha (p q) : A p q = A q p := h.pair u p u q
  have hw (p q) : W (j p) (j q) = W p q := h.last_invariant v (j v) p (j q)
  have ht := product_average e ho A W ha (h.bisectionRow_symm a v) hw
  rw [hh]
  simp only [Finset.sum_add_distrib,ht]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hW : W (e i) (e k) = linePart T (j) v v (e i) (e k) := (h.line_diag a _ _ _).symm
  rw [hW]
  dsimp only [A,C,linePart,antiPart,sectionRow,mixedRow,LinearMap.coe_mk,AddHom.coe_mk]
  ring

end AncientKRF.TwoPlanes
end
