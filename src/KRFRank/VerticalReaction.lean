import KRFRank.PairPerturb
import KRFRank.ShiftedTrace
import KRFRank.BisectionReaction
import KRFRank.HolTraceGeneral
import KRFRank.PairTime

/-! # Quantitative lower bound on the bisectional reaction from the vertical Hessian -/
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

local notation "Vx" => TangentSpace I x
local notation "T" => paperRm g x
local notation "j" => J x
variable {P : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ} {C δ η : ℝ}

namespace VerticalBound
variable (h : VerticalBound g J u v η)
include h

theorem shifted (hk : IsKahler g J)
    (he : ∀ i k, g.inner x (e i) (e k) = if i = k then 1 else 0) :
    -(η * rate g x u v + (Rk:ℝ) * η^2) ≤
      ∑ i, ∑ k, (linePart T (j) u u (e i) (e k) * linePart T (j) v v (e i) (e k) -
        antiPart T (j) u v (e i) (e k)^2) := by
  let A (a : Vx) := η • (g.inner x a).toLinearMap
  have ha (a b : Vx) : A a b = η * g.inner x a b := rfl
  have hs (a b : Vx) : A a b = A b a := by rw [ha,ha,g.symm]
  let k := hk.identities x
  let hs' := paperRm_smul g x
  have hp (a b : Vx) :
      0 ≤ bisec T (j) v a + bisec T (j) u b - 2 * antiPart T (j) u v a b + A a a + A b b := by
    have hh := add_le_add (h a b) (h (j a) (-j b))
    rw [k.vertical_average,weight,weight,map_neg,map_neg,neg_apply,neg_neg,
      hk.orthogonal,hk.orthogonal] at hh
    rw [ha,ha]
    linarith only [hh]
  have ht := k.anti_trace hs' e u v A hs hp
  simp only [ha,he] at ht
  have hu (z : Vx) : ∑ i, linePart T (j) z z (e i) (e i) = 2 * ricciTensor g x z z := by
    simp only [k.line_diag hs',bisectionRow_diag,bisectional_trace hk he]
  have hi := shifted_trace (fun i l => linePart T (j) u u (e i) (e l))
    (fun i l => linePart T (j) v v (e i) (e l))
    (fun i l => antiPart T (j) u v (e i) (e l)) η ht
  simp only [hu,Fintype.card_fin] at hi
  exact hi

theorem reaction (hk : IsKahler g J) :
    -(η * rate g x u v + (Rk:ℝ) * η^2) ≤
      2 * curvatureQuadraticCombination g (metricRm04 g) x (vec4 u (j u) v (j v)) := by
  obtain ⟨f,hf⟩ := exists_orthonormal_basis g x
  rw [bisection_reaction hk hf]
  exact (h.shifted hk hf).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _))

end VerticalBound

end AncientKRF.TwoPlanes
end
