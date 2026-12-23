import KRFRank.ContactProjection
import KRFRank.LineReaction

/-! # The contribution of the contact line -/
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

variable (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
include he

theorem axial {i : Fin Rk} (hi : e i = v) (hd : U v v = c)
    (hp : ∀ w, g.inner x w w = 1 → g.inner x v w = 0 → U v w ^ 2 ≤ η^2)
    (hk : ∀ z, (paperRm g x u v u z - paperRm g x u (J x v) u (J x z))^2 = (U v z)^2) :
    lineReaction (paperRm g x) (J x) e u v ≤ (c/2+η/4)*U v v + ((Rk:ℝ)+2)*η^2 := by
  have h₀ (z) : paperRm g x u (J x u) v (J x z) = U v z := rfl
  calc
    _ ≤ ∑ j, ((if j = i then c^2/2 else 0) + η^2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hk,h₀]
      by_cases hij : j = i
      · rw [hij,hi,hd,ite_eq_left rfl]
        linarith only [sq_nonneg η]
      have hv := hp (e j) (by simp [he]) (by rw [← hi]; simp [he,Ne.symm hij])
      rw [ite_eq_right hij]
      linarith only [hv,sq_nonneg η]
    _ ≤ _ := by
      have hc : 0 ≤ c := h.value ▸ h.bk u u
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hd]
      linarith only [mul_nonneg h.nonneg hc,sq_nonneg η]

theorem first_axis {i : Fin Rk} (hi : e i = u) :
    lineReaction (paperRm g x) (J x) e u u ≤ (c/2+η/4)*U u u + ((Rk:ℝ)+2)*η^2 := by
  refine h.axial he hi h.value (fun _ hv ho => h.mixed_sq hv ho) ?_
  intro z
  have hz : paperRm g x u u u z = 0 := by linarith only [(h.kahler.identities x).skew u u u z]
  rw [hz,zero_sub,neg_sq]
  rfl

theorem second_axis {i : Fin Rk} (hi : e i = J x u) :
    lineReaction (paperRm g x) (J x) e u (J x u) ≤
      (c/2+η/4)*U (J x u) (J x u) + ((Rk:ℝ)+2)*η^2 := by
  have k := h.kahler.identities x
  have hd : U (J x u) (J x u) = c := (k.b_J_right u u).trans h.value
  refine h.axial he hi hd (fun _ hv ho => h.rotated_mixed_sq hv ho) ?_
  intro z
  have hz : paperRm g x u u u (J x z) = 0 := by linarith only [k.skew u u u (J x z)]
  rw [bisectionRow_split,h.kahler.square,k.neg₂,hz,neg_zero,sub_zero,add_zero]

end LineContact

end AncientKRF.TwoPlanes
end
