import KRFRank.PairStrict
import KRFSteady.Normalize

/-! # Varying the two line vectors in the Ricci direction -/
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
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I


def ricPath (g : SmoothRiemannianMetric I M) (x : M) (w : TangentSpace I x) (s : ℝ) :
    TangentSpace I x := w + s • ricciSharp g x w

private theorem vary_four {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => V) ℝ) (p q : Fin 4 → V) :
    HasDerivAt (fun t : ℝ => A (p + t • q))
      (∑ i, A (Function.update p i (q i))) 0 := by
  have hq : HasDerivAt (fun t : ℝ => p + t • q) q 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const q).const_add p
  have hf := (A.hasFDerivAt (p + (0:ℝ) • q)).comp_hasDerivAt 0 hq
  rw [zero_smul,add_zero,ContinuousMultilinearMap.linearDeriv_apply] at hf
  exact hf

theorem drift_deriv (g : SmoothRiemannianMetric I M) (x : M) (a b c d : TangentSpace I x) :
    HasDerivAt (fun t => metricRm04 g x (vec4 (ricPath g x a t) (ricPath g x b t)
      (ricPath g x c t) (ricPath g x d t))) (ricciDrift g x (vec4 a b c d)) 0 := by
  let p := vec4 (I := I) a b c d
  let q := fun i => ricciSharp g x (p i)
  have he (t : ℝ) : vec4 (I := I) (ricPath g x a t) (ricPath g x b t)
      (ricPath g x c t) (ricPath g x d t) = p + t • q := by
    funext i; fin_cases i <;> rfl
  have hd := vary_four (V := TangentSpace I x) (metricRm04At g x) p q
  rw [Fin.sum_univ_four] at hd
  simp only [he,metricRm04_apply]
  rw [ricciDrift_apply]
  refine hd.congr_deriv ?_
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  all_goals
    congr 1
    funext i
    fin_cases i <;> rfl

theorem line_drift (hk : IsKahler g J) (x : M) (u v : TangentSpace I x) :
    HasDerivAt (fun t => metricRm04 g x (vec4 (ricPath g x u t) (J x (ricPath g x u t))
      (ricPath g x v t) (J x (ricPath g x v t))))
      (ricciDrift g x (vec4 u (J x u) v (J x v))) 0 := by
  have he (w : TangentSpace I x) (s : ℝ) : J x (ricPath g x w s) = ricPath g x (J x w) s := by
    rw [ricPath,map_add,map_smul,ricPath,Harnack.Steady.commute hk]
  simp only [he]
  exact drift_deriv g x _ _ _ _

theorem pair_drift (hk : IsKahler g J) (x : M) (u v : TangentSpace I x) :
    HasDerivAt (fun t => onPair J x (ricPath g x u t) (ricPath g x v t) (metricRm04 g x))
      (onPair J x u v (ricciDrift g x)) 0 :=
  ((line_drift hk x u u).add (line_drift hk x v v)).sub ((line_drift hk x u v).const_mul 2)

end AncientKRF.TwoPlanes
end
