import KRFRank.RicciDiagonal

/-! # Curvature term in the Ricci equation on the largest eigenline -/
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

set_option maxHeartbeats 1000000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
variable {e : Fin 4 → TangentSpace I x}

variable {c : ℝ}

theorem Adapted.contraction_lines (he : Adapted g J x e) (hk : IsKahler g J)
    (hd : Module.finrank ℝ E = 4) (hm : ricciTensor g x (e 0) (e 0) = c)
    (hb : ∀ z, g.inner x z z = 1 → ricciTensor g x z z ≤ c)
    (z : TangentSpace I x) :
    rmRicciContraction g x (vec2 z z) =
      c * bisec (paperRm g x) (J x) z (e 0) +
      ricciTensor g x (e 2) (e 2) * bisec (paperRm g x) (J x) z (e 2) := by
  rw [he.ricci_contraction hk hd]
  have hs (i : Fin 4) :
      (∑ j, paperRm g x z (e j) z (e i) * ricciTensor g x (e j) (e i)) =
      paperRm g x z (e i) z (e i) *
        (if i.val < 2 then c else ricciTensor g x (e 2) (e 2)) := by
    rw [Finset.sum_eq_single i,he.max_diagonal hk hm hb i i,ite_eq_left rfl]
    · intro j _ h
      rw [he.max_diagonal hk hm hb j i,ite_eq_right h,mul_zero]
    simp
  simp only [hs,Fin.sum_univ_four]
  rw [(hk.identities x).b_sectional,(hk.identities x).b_sectional,← he.first,← he.second]
  norm_num
  ring

theorem Adapted.max_defect (he : Adapted g J x e) (hk : IsKahler g J)
    (hd : Module.finrank ℝ E = 4) (hm : ricciTensor g x (e 0) (e 0) = c)
    (hb : ∀ z, g.inner x z z = 1 → ricciTensor g x z z ≤ c)
    (z : TangentSpace I x) (hu : g.inner x z z = 1) (hz : ricciTensor g x z z = c) :
    ricciSquare g x (vec2 z z) - rmRicciContraction g x (vec2 z z) =
      (c - ricciTensor g x (e 2) (e 2)) * bisec (paperRm g x) (J x) z (e 2) := by
  have hs : ricciSquare g x (vec2 z z) = c*c := by
    rw [he.ricci_square hd]
    have heq (i : Fin 4) : ricciTensor g x z (e i) * ricciTensor g x (e i) z =
        c * c * (g.inner x (e i) z * g.inner x (e i) z) := by
      rw [ricciTensor_symm g x (e i) z,ric_eigen hu hz hb,g.symm x z (e i)]
      ring
    have h₁ := he.inner hd z z
    unfold part at h₁
    simp only [heq,← Finset.mul_sum,Fin.sum_univ_four]
    rw [add_assoc (g.inner x (e 0) z * g.inner x (e 0) z + _),← h₁,hu,mul_one]
  rw [hs,he.contraction_lines hk hd hm hb]
  have hr := (he.ricci_lines hk hd z).symm.trans hz
  linarith only [congrArg (c * ·) hr]

end AncientKRF.TwoPlanes
end
