import KRFSplitting.Reaction
import DifferentialGeometry.Geometry.Connection.Laplacian.CovariantTensor
import DifferentialGeometry.Geometry.Metric.RicciSoliton.WeightedRicci

/-! # Weighted Ricci equation in the bundle convention of the rank principle -/
noncomputable section
open Bundle Manifold CovariantDerivative
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF.Sphere
set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M} {f : C^∞⟮I, M; ℝ⟯}

theorem ricci_drift (hs : gradientRicciSoliton g f 1)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) (x : M) (v : TangentSpace I x) :
    rawBundleConnLap g ((leviCivitaConnection g).multilinear 2)
      (fun y => metricRicci g y) x (fun _ => v) +
    ((leviCivitaConnection g).multilinear 2) (fun y => metricRicci g y)
      x (-gradFun g f x) (fun _ => v) ≤ metricRicci g x (fun _ => v) := by
  have he : (fun _ : Fin 2 => v) = vec2 (I := I) v v := by funext i; fin_cases i <;> rfl
  rw [he,map_neg,neg_apply,← sub_eq_add_neg,
    rawBundleConnLap_multilinear_eq_roughLap0SField]
  have h0 := gradientRicciSoliton_weightedRoughLaplacian_ricci hs x
  have hw : weightedRoughLaplacian0S g f (metricRicci g) x (vec2 v v) =
      roughLap0SField g (metricRicci g) x (vec2 v v) -
      (leviCivitaConnection g).multilinear 2 (fun y => metricRicci g y)
        x (gradFun g f x) (vec2 v v) := by
    rw [← TensorNabla.totalNabla0SFun_apply_eq_multilinear]
    rfl
  rw [← hw,h0,one_smul,two_smul,TensorField.Tensor0SSpace.sub_apply,add_apply]
  have hc := (hk.contraction_bounds x (hb x) v).1
  exact sub_le_self _ (add_nonneg hc hc)

end AncientKRF.Sphere
end
