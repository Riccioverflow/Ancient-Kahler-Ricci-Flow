import FullKRF.DualContact
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Quadratic separation of a support from every other element of the dual base -/
noncomputable section
open Set Filter Topology
namespace AncientKRF
namespace Paper
set_option maxHeartbeats 520000
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => X →L[ℝ] ℝ

namespace DualSlice
variable {L : Set (X →L[ℝ] ℝ)} {S T : X} {p : X →L[ℝ] ℝ}

variable {ι : Type*} [Fintype ι]

def penalty (b : Module.Basis ι ℝ X) (p q : D) : ℝ :=
  -∑ i, (q (b i) - p (b i))^2

def direction (b : Module.Basis ι ℝ X) (p q : D) : X :=
  -∑ i, (2 * (q (b i) - p (b i))) • b i

theorem penalty_cont (b : Module.Basis ι ℝ X) (p : D) : Continuous (penalty b p) := by
  unfold penalty
  fun_prop

theorem direction_cont (b : Module.Basis ι ℝ X) (p : D) : Continuous (direction b p) := by
  unfold direction
  fun_prop

theorem penalty_nonpos (b : Module.Basis ι ℝ X) (p q : D) : penalty b p q ≤ 0 :=
  neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem penalty_eq (b : Module.Basis ι ℝ X) (p q : D) : penalty b p q = 0 ↔ q = p := by
  refine ⟨fun h => ?_,fun he => by simp [penalty,he]⟩
  suffices q.toLinearMap = p.toLinearMap from ContinuousLinearMap.ext fun x => LinearMap.congr_fun this x
  apply b.ext
  intro i
  have he := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun i =>
    (q (b i) - p (b i))^2) (fun _ _ => sq_nonneg _)).mp (neg_eq_zero.mp h)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (he i (Finset.mem_univ i)))

theorem penalty_variation (b : Module.Basis ι ℝ X) (p : D) :
    Variation L S (penalty b p) (direction b p) := by
  intro q _ r _
  let a (t : ℝ) := (1-t) • q + t • r
  have he (i) : HasDerivAt (fun t => (a t (b i) - p (b i))^2)
      (2 * (q (b i) - p (b i)) * (r (b i) - q (b i))) 0 := by
    have hv : HasDerivAt (fun t => a t (b i)) (-1 * q (b i) + 1 * r (b i)) 0 := by
      exact (((hasDerivAt_id' (0:ℝ)).const_sub 1).mul_const (q (b i))).add
        ((hasDerivAt_id' (0:ℝ)).mul_const (r (b i)))
    have hh := (hv.sub_const (p (b i))).pow 2
    simp only [show a 0 = q by simp [a],Nat.cast_ofNat,show 2-1 = (1 : ℕ) from rfl,pow_one,
      neg_one_mul,one_mul,neg_add_eq_sub] at hh
    exact hh
  unfold direction penalty
  simp only [map_neg,map_sum,map_smul,smul_eq_mul]
  rw [show ∀ a b : ℝ, -a - -b = -(a - b) by intros; ring,← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  exact (HasDerivAt.fun_sum (fun i _ => he i)).neg

end DualSlice

end Paper
end AncientKRF
end
