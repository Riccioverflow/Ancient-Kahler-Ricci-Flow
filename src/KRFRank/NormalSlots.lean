import KRFRank.Contraction
import DifferentialGeometry.Geometry.Connection.NormalSection
import DifferentialGeometry.Geometry.Operator.HessianExtrema
import DifferentialGeometry.Geometry.Operator.CovariantTensor

/-! # Normal extensions and first derivatives of slot corrections -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1800000


open TensorNabla.Iterated TensorNabla.Regularity
open HomBundle.General
variable {s : ℕ}

local notation "VF" => ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)
local notation "TF" => Field.Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)

omit [I.Boundaryless] [CompleteSpace E] in
theorem normal_derivative (g : SmoothRiemannianMetric I M) (T : TF s)
    (V : Fin s → VF) (X : VF) (p : M) (hV : ∀ i, metricCov g (V i) p = 0) :
    mvfderiv (I := I) (fun y => T y (fun i => V i y)) p (X p) =
      metricNabla0S g T p (Fin.cons (X p) (fun i => V i p)) := by
  have h : TotalNabla0SRealizes s (metricCov g) T (metricNabla0S g T) :=
    totalNabla0S_realizes s (metricCov g) T _
  rw [h.eval_smooth_slots X V p]
  refine (sub_zero _).symm.trans (congrArg (_ - ·) ?_)
  symm
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show metricCov g (fun y => V i y) p = 0 from hV i, zero_apply]
  exact (T p).map_update_zero _ i

omit [I.Boundaryless] [CompleteSpace E] in
theorem correction (g : SmoothRiemannianMetric I M) (T : TF s)
    (V : Fin s → VF) (X : VF) (p : M) (hV : ∀ i, metricCov g (V i) p = 0)
    (hn : ∀ i (w : TangentSpace I p), T p (Function.update (fun j => V j p) i w) = 0)
    (i : Fin s) :
    let f := fun y => T y (Function.update (fun j => V j y) i (metricCov g (V i) y (X y)))
    MDifferentiableAt I 𝓘(ℝ,ℝ) f p ∧ mvfderiv (I := I) f p (X p) = 0 := by
  let A : VF := ⟨fun y => metricCov g (V i) y (X y),
    contMDiff_covariantDerivative_apply_section I M E (TangentSpace I) (leviCivitaConnection g) X (V i)⟩
  let W := Function.update V i A
  have hW (y : M) : (fun j => W j y) =
      Function.update (fun j => V j y) i (metricCov g (V i) y (X y)) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [W, Function.update_self]
      rfl
    · simp only [W, Function.update_of_ne hj]
  have hi : W i p = 0 := by
    change (fun j => W j p) i = 0
    rw [hW, Function.update_self, hV i, zero_apply]
  dsimp only
  simp_rw [← hW]
  refine ⟨(tensor0SField_eval_smooth_slots_contMDiffAt T W p).mdifferentiableAt (by simp), ?_⟩
  have h : TotalNabla0SRealizes s (metricCov g) T (metricNabla0S g T) :=
    totalNabla0S_realizes s (metricCov g) T _
  have he := h.eval_smooth_slots X W p
  have hz : metricNabla0S g T p (Fin.cons (X p) (fun j => W j p)) = 0 :=
    (metricNabla0S g T p).map_coord_zero i.succ (by simp [hi])
  rw [hz, Finset.sum_eq_zero, sub_zero] at he
  · exact he.symm
  · intro j _
    by_cases hj : j = i
    · subst j
      rw [hW, Function.update_idem]
      exact hn i _
    · exact (T p).map_coord_zero i (by rw [Function.update_of_ne (Ne.symm hj)]; exact hi)

end AncientKRF.Sectional
end
