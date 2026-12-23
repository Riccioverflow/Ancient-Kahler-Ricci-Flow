import KRFRank.ReactionAverage
import KRFRank.OrthogonalRow
import KRFRank.Contraction

/-! # Holomorphic reaction as the difference of two sums of squares -/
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

def lineReaction {V : Type*} (T : V → V → V → V → ℝ) (K : V → V)
    {ι : Type*} [Fintype ι] (b : ι → V) (a v : V) : ℝ :=
  ∑ j, (T a (K a) v (K (b j)) ^ 2 - (T a v a (b j) - T a (K v) a (K (b j))) ^ 2/2)

omit [BoundarylessManifold I M] in
theorem hol_reaction_sum (hk : IsKahler g J)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (u : TangentSpace I x) :
    curvatureQuadraticCombination g (metricRm04 g) x (vec4 u (J x u) u (J x u)) =
      ∑ i, lineReaction (paperRm g x) (J x) e u (e i) := by
  let k := hk.identities x
  let S := k.sectionRow (paperRm_smul g x) u
  have hs (v w) : S v w = S w v := k.pair u v u w
  have h := reaction_average e (hk.square x) (orth_pair_J hk he) S hs
  rw [Sectional.combination g x e he,Finset.sum_comm]
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [k.moveJ,k.moveJ_last]
    dsimp only [S,sectionRow,LinearMap.coe_mk,AddHom.coe_mk]
    ring
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have ht := k.bisectionRow_split (paperRm_smul g x) u (e i) (e j)
  change paperRm g x u (J x u) (e i) (J x (e j)) = _ at ht
  rw [ht]
  rfl


end AncientKRF.TwoPlanes
end
