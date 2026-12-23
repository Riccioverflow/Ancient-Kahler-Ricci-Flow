import KRFExperiment.Geometry
import DifferentialGeometry.Geometry.Curvature.PIdentities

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

namespace Harnack

abbrev VF (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] := ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)

def Normal (g : SmoothRiemannianMetric I M) (x : M) (A : VF I M) : Prop :=
  ∀ W : VF I M, (metricCov g (fun y => A y) x) (W x) = 0

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem normal_eval (g : SmoothRiemannianMetric I M) (x : M)
    (D A B C F : VF I M) (ha : Normal g x A) (hb : Normal g x B)
    (hc : Normal g x C) (hf : Normal g x F) :
    totalNabla0SFun 4 (metricCov g) (metricRm04 g) x
        (vec5 (D x) (A x) (B x) (C x) (F x)) =
      mvfderiv (I := I) (fun y => metricRm04StandardAt g y (A y) (B y) (C y) (F y))
        x (D x) := by
  let V : Fin 4 → VF I M := ![A,B,C,F]
  have v (p : M) : (fun i => V i p) = vec4 (A p) (B p) (C p) (F p) := by
    funext i; fin_cases i <;> rfl
  have w : vec5 (D x) (A x) (B x) (C x) (F x) =
      Fin.cons (D x) (fun i => V i x) := by
    funext i; fin_cases i <;> rfl
  rw [w, totalNabla0SFun_apply_section]
  have h := TensorNabla.Regularity.nabla0SFun_eval_smooth_slots (metricCov g) D V (metricRm04 g) x
  have hz (i : Fin 4) : (metricCov g (fun p => V i p) x) (D x) = 0 := by
    fin_cases i
    · exact ha D
    · exact hb D
    · exact hc D
    · exact hf D
  refine h.trans ?_
  rw [Finset.sum_eq_zero,sub_zero]
  · have hr : (fun p => metricRm04 g p (fun i => V i p)) =
        (fun p => metricRm04StandardAt g p (A p) (B p) (C p) (F p)) := by
      funext p
      rw [v, metricRm04_apply]
      rfl
    rw [hr]
  · intro i _
    rw [hz]
    exact (metricRm04 g x).map_coord_zero i (by simp)

end Harnack
end AncientKRF
