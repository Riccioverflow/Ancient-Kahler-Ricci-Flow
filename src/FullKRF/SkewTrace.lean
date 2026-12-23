import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # The trace of the square of a skew endomorphism -/
noncomputable section
namespace AncientKRF
namespace Paper
namespace CurvatureTrace

open LinearMap
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    (B : LinearMap.BilinForm ℝ V) {A : Module.End ℝ V}


def Skew (A : Module.End ℝ V) := ∀ u v, B (A u) v = -B u (A v)

theorem proj (e : Module.Basis ι ℝ V) (ho : ∀ i j, i ≠ j → B (e i) (e j) = 0)
    (v : V) (i : ι) :
    B (e i) v = e.repr v i * B (e i) (e i) := by
  calc
    B (e i) v = B (e i) (∑ j, e.repr v j • e j) := congrArg _ (e.sum_repr v).symm
    _ = _ := by
      rw [map_sum,Finset.sum_eq_single i]
      · rw [map_smul,smul_eq_mul]
      · intro j _ hj
        rw [map_smul,ho i j (Ne.symm hj),smul_zero]
      · simp

theorem skew_trace [FiniteDimensional ℝ V] (hb : B.IsSymm)
    (hp : ∀ v, v ≠ 0 → 0 < B v v) (ha : Skew B A) :
    trace ℝ V (A * A) ≤ 0 := by
  classical
  obtain ⟨e,he⟩ := LinearMap.BilinForm.exists_orthogonal_basis hb
  rw [trace_eq_matrix_trace ℝ e,Matrix.trace]
  apply Finset.sum_nonpos
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  change e.repr (A (A (e i))) i ≤ 0
  apply nonpos_of_mul_nonpos_left _ (hp _ (e.ne_zero i))
  rw [← proj B e he,show B (e i) (A (A (e i))) = - B (A (e i)) (A (e i)) by rw [ha (e i),neg_neg]]
  apply neg_nonpos.mpr
  by_cases h : A (e i) = 0
  · simp [h]
  exact (hp _ h).le

variable [DecidableEq ι]

theorem trace_orthonormal (e : Module.Basis ι ℝ V)
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) (A : Module.End ℝ V) :
    trace ℝ V A = ∑ i, B (e i) (A (e i)) := by
  rw [trace_eq_matrix_trace ℝ e,Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  change e.repr (A (e i)) i = _
  rw [proj B e (fun i j h => by rw [he,ite_eq_right h]),he,ite_eq_left rfl,mul_one]

theorem trace_sq (e : Module.Basis ι ℝ V)
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) (ha : Skew B A) :
    -trace ℝ V (A * A) = ∑ i, B (A (e i)) (A (e i)) := by
  rw [trace_orthonormal B e he,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (ha (e i) (A (e i))).symm

end CurvatureTrace

end Paper
end AncientKRF
end
