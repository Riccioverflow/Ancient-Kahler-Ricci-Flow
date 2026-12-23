import FullKRF.PicComplex

/-! # Contracting the quadratic curvature tensor on four complex vectors -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

open DifferentialGeometry.Geometry.Curvature
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → V → V → V → ℝ}

def term (T : V → V → V → V → ℝ) (p q x u y v : V) : ℝ :=
  T x p u q * T y p v q - T x p u q * T v p y q +
    (T x p y q * T u p v q - T x p v q * T u p y q)

def total (e : ι → V) (T : V → V → V → V → ℝ) (x u y v : V) :=
  ∑ i, ∑ j, term T (e i) (e j) x u y v

omit [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem expand_term (T : V → V → V → V → ℝ) (p q : V) (x u y v : V × V) :
    extendCurvature (term T p q) x u y v =
      interlace T x u p q * interlace T y v p q -
      interlace T x u p q * interlace T v y p q +
      (interlace T x y p q * interlace T u v p q -
       interlace T x v p q * interlace T u y p q) := by
  apply Complex.ext <;> simp [term,extendCurvature,extendPair,interlace] <;> ring

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem expand_total (e : ι → V) (T : V → V → V → V → ℝ) (x u y v : V × V) :
    extendCurvature (total e T) x u y v =
      ∑ i, ∑ j, extendCurvature (term T (e i) (e j)) x u y v := by
  simp only [extendCurvature,extendPair,total,Complex.ofReal_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]

theorem contracted (e : ι → V) (h : IsAlgCurvForm T) (x u y v : V × V) :
    2 * extendCurvature (total e T) x u y v =
      ∑ i, ∑ j, (extendPair T x u (e i) (e j) * extendPair T y v (e i) (e j) +
        2 * (interlace T x y (e i) (e j) * interlace T u v (e i) (e j) -
        interlace T x v (e i) (e j) * interlace T u y (e i) (e j))) := by
  rw [expand_total]
  simp only [expand_term,exchange_pair h y v,Finset.sum_add_distrib]
  rw [mul_add]
  simp only [← Finset.mul_sum]
  congr 1
  rw [two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← alternating_pair h,← alternating_pair h]
  ring

end AncientKRF.Paper.Isotropic
end
