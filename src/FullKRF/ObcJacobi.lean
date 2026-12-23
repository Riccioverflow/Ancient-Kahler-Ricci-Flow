import FullKRF.ObcNormal
import KRFRank.AntiTrace

/-! # The two null directions in the averaged bisectional form -/
noncomputable section
namespace AncientKRF.Paper.Orthogonal
open KahlerIdentities
set_option maxHeartbeats 1200000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (k : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)
variable {ι : Type*} [Fintype ι] (e : ι → V) (u v : V)

def quad (T : V → V → V → V → ℝ) (J : V →ₗ[ℝ] V) (u v a b : V) :=
  bisec T J v a + bisec T J u b - 2 * antiPart T J u v a b

def lifted (T : V → V → V → V → ℝ) (J : V →ₗ[ℝ] V) (e : ι → V) (u v : V) :
    Blocks ι where
  A i k := linePart T J v v (e i) (e k)
  B i k := linePart T J u u (e i) (e k)
  C i k := -antiPart T J u v (e i) (e k)

def antiTrace (T : V → V → V → V → ℝ) (J : V →ₗ[ℝ] V) (e : ι → V) (u v : V) :=
  ∑ i, ∑ k, (linePart T J u u (e i) (e k) * linePart T J v v (e i) (e k) -
    antiPart T J u v (e i) (e k)^2)

include k
omit [Fintype ι] in
theorem null_real : quad T J u v u (-v) = 0 := by
  have hz : T u u v v = 0 := by linarith only [k.skew u u v v]
  rw [quad,k.b_symm v u]
  simp only [bisec,antiPart,map_neg,k.neg₃,k.neg₄,hz]
  ring

omit [Fintype ι] in
theorem null_imag : quad T J u v (J u) (J v) = 0 := by
  have hz : T u u v v = 0 := by linarith only [k.skew u u v v]
  rw [quad,k.b_J_right,k.b_J_right,k.b_symm v u]
  simp only [bisec,antiPart,k.square,k.neg₂,k.neg₄,hz]
  ring

theorem lifted_pairing : (lifted T J e u v).pairing = antiTrace T J e u v := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  dsimp only [lifted]
  rw [k.anti_symm u v (e l) (e i)]
  ring

include hom

omit [Fintype ι] in
theorem lifted_symmetric : (lifted T J e u v).symmetric := by
  constructor <;> intro i l <;> simp only [lifted,k.line_diag hom] <;>
    exact k.bisectionRow_symm hom _ _ _

theorem lifted_eval (x y : ι → ℝ) :
    (lifted T J e u v).eval x y = quad T J u v (∑ i, x i • e i) (∑ i, y i • e i) := by
  let A := k.bisectionRow hom v
  let B := k.bisectionRow hom u
  let C := k.antiRow hom u v
  have hc (a b : V) : C a b = C b a := k.anti_symm u v a b
  have h₁ := pair_double_sum e A (k.bisectionRow_symm hom v) x x
  have h₂ := pair_double_sum e B (k.bisectionRow_symm hom u) y y
  have h₃ := pair_double_sum e C hc x y
  have h₄ := pair_double_sum e C hc y x
  rw [hc (∑ i, y i • e i)] at h₄
  dsimp only [Blocks.eval,lifted]
  have he (a b : V) : antiPart T J u v a b = C a b := rfl
  simp only [k.line_diag hom,he,hc,neg_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  unfold quad
  change (∑ i, ∑ l, A (e i) (e l) * (x i*x l)) +
    (∑ i, ∑ l, B (e i) (e l) * (y i*y l)) +
    -(∑ i, ∑ l, C (e i) (e l) * (x i*y l)) +
    -(∑ i, ∑ l, C (e i) (e l) * (y i*x l)) = _
  rw [h₁,h₂,h₃,h₄]
  simp only [A,B,bisectionRow_diag,he]
  ring

end AncientKRF.Paper.Orthogonal
end
