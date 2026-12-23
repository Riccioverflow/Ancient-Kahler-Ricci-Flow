import KRFFactor.PairingForm
import DifferentialGeometry.Geometry.Connection.ConnectionDifference.Basic
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.Torsion

/-! # The difference of two Kähler connections is complex bilinear -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.DifferentialForm (ofCotangent exteriorDerivative exteriorDerivative_ofCotangent_apply)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

namespace AncientKRF.Factor
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}
  {J : TangentJ I M}


open ConnectionDifference
variable {g₀ : SmoothRiemannianMetric I M}

theorem difference_comm (g g₀ : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    connectionDifference g g₀ x v w = connectionDifference g g₀ x w v := by
  obtain ⟨V,rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x v
  obtain ⟨W,rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x w
  exact difference_symm_of_torsion_eq (leviCivitaConnection g) (leviCivitaConnection g₀)
    (by rw [leviCivitaConnection_torsion_eq_zero,leviCivitaConnection_torsion_eq_zero]) W V

omit [BoundarylessManifold I M] [CompleteSpace E] in
theorem difference_rotate (h : IsKahler g J) (h₀ : IsKahler g₀ J)
    (x : M) (v w : TangentSpace I x) :
    connectionDifference g g₀ x (J x v) w = J x (connectionDifference g g₀ x v w) := by
  obtain ⟨V,rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x v
  have hv := h.smooth V V.contMDiff
  rw [connectionDifference_apply g g₀ ((hv x).mdifferentiableAt (by simp)),
    connectionDifference_apply g g₀ ((V.contMDiff x).mdifferentiableAt (by simp)),
    h.parallel V V.contMDiff,h₀.parallel V V.contMDiff,map_sub]

theorem difference_rotate_right (h : IsKahler g J) (h₀ : IsKahler g₀ J)
    (x : M) (v w : TangentSpace I x) :
    connectionDifference g g₀ x v (J x w) = J x (connectionDifference g g₀ x v w) := by
  rw [difference_comm g g₀ x v,difference_rotate h h₀,difference_comm g g₀ x w]

end AncientKRF.Factor
end
