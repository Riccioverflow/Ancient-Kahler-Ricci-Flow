import KRFBarrier.Diagonal
import KRFHarnack.Exact

/-! # A quantitative contact bound for the actual algebraic reaction. -/
noncomputable section
namespace AncientKRF.Harnack
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
  {g : Form V} {J : V →ₗ[ℝ] V} {D : Data V} {δ ψ : ℝ} {w z : V}
  {e : ι → V} [DecidableEq ι] {X X' Y : ι → ℝ}

/-- The three costs of the diagonal terms, in terms of the two traces. -/
def cost (n : ℕ) (r s A B : ℝ) : ℝ := r * A + s * B + n * r * s

theorem Touch.defect (h : Euclidean g J) (k : Compatible D J)
    (a : Touch D J g δ ψ w z) (hp : 0 ≤ ψ)
    (he : ∀ i j, g (e i) (e j) = if i = j then 1 else 0)
    (hj : SkewFrame e J) (hx : Represents e X w) (hx' : Represents e X' (J w))
    (hy : Represents e Y z) :
    0 ≤ D.exactBlock e X Y + D.exactBlock e X' Y +
      cost (Fintype.card ι) (3 * ψ * g w w) (δ + 3 * ψ * g z z)
        (tr e (paired J (D.shiftM z))) (tr e (paired J (D.B w))) := by
  have b := diagonal_bound he h.comm (paired J (D.B w)) (paired J (D.shiftM z))
    (mixed J (D.shiftP z w)) (3 * ψ * g w w) (δ + 3 * ψ * g z z)
    (paired_symm _ (D.B_symm w)) (paired_symm _ (D.shift z).symm) (a.averaged h k hp)
  have p := add_le_add (D.le_exactBlock e X Y) (D.le_exactBlock e X' Y)
  rw [D.hJ_eq hx hy,D.hJ_eq hx' hy,D.rotated_B k] at p
  have v : D.shiftP z (J w) = -leftJ J (D.shiftP z w) :=
    (D.shift z).rotated_P (D.shift_compatible k z) w
  rw [v,pair_reaction hj k.square] at p
  unfold cost
  linarith only [p,b]

end AncientKRF.Harnack
