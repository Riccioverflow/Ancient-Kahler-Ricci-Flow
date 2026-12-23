import KRFJets.Rotate
import KRFJets.Time

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)


omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem Rot.first (h : IsKahler g J) {A C : TF 1} (hr : Rot J A C) (x : M)
    (u y : TangentSpace I x) :
    d1 g C x (vec2 u y) = -d1 g A x (vec2 u (J x y)) := by
  obtain ⟨D,hd,_⟩ := exists_cov_zero_at_apply (metricCov g) x u
  obtain ⟨Y,hy,hY⟩ := exists_cov_zero_at_apply (metricCov g) x y
  subst u y
  have he : (fun p => C p (one (Y p))) = -(fun p => A p (one (turn h Y p))) :=
    funext fun p => hr p (Y p)
  rw [on_normal_one g C x D Y hY,he,mvfderiv_neg,neg_apply]
  exact congrArg Neg.neg (on_normal_one g A x D (turn h Y) (turn_normal h x Y hY)).symm

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem Rot.second (h : IsKahler g J) {A C : TF 1} (hr : Rot J A C) (x : M)
    (u y : TangentSpace I x) :
    d2 g C x (Fin.cons u (Fin.cons u (one y))) =
      -d2 g A x (Fin.cons u (Fin.cons u (one (J x y)))) := by
  obtain ⟨D,hd,hD⟩ := exists_cov_zero_at_apply (metricCov g) x u
  obtain ⟨Y,hy,hY⟩ := exists_cov_zero_at_apply (metricCov g) x y
  subst u y
  have he : (fun p => d1 g C p (vec2 (D p) (Y p))) =
      -(fun p => d1 g A p (vec2 (D p) (turn h Y p))) :=
    funext fun p => hr.first h p (D p) (Y p)
  rw [d2_eq,d2_eq,on_normal_two g _ x D D Y hD hY,he,mvfderiv_neg,neg_apply]
  exact congrArg Neg.neg (on_normal_two g (d1 g A) x D D (turn h Y) hD
    (turn_normal h x Y hY)).symm

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem Rot.trace (h : IsKahler g J) {A C : TF 1} (hr : Rot J A C) (x : M)
    (y : TangentSpace I x) :
    lap g C x (one y) = - lap g A x (one (J x y)) := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis g x
  rw [lap_sum g _ x e he,lap_sum g A x e he,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hr.second h x (e i) y

theorem Rot.moving (h : IsKahler g J) {F G : ℝ → TF 1}
    (hr : ∀ r, Rot J (F r) (G r)) (x : M) (t c : ℝ) (hf : Moves g F x t c) :
    Moves g G x t c := by
  intro v
  have ev : v = one (v 0) := by funext i; fin_cases i; rfl
  rw [ev]
  have he : (fun r => G r x (one (v 0))) = (fun r => -F r x (one (J x (v 0)))) :=
    funext fun r => hr r x _
  rw [he]
  convert (hf (one (J x (v 0)))).neg using 1
  rw [speed_one,speed_one,(hr t).trace h,hr t,hr t,h.ricci_commutes]
  ring

end Harnack.Jets
end AncientKRF
