import KRFBarrier.Cost

/-! # Normalized contacts and uniform bounds on the two traces. -/
noncomputable section
namespace AncientKRF.Harnack
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
  {g : Form V} {J : V →ₗ[ℝ] V} {D : Data V} {δ ψ b C : ℝ} {w z : V}
  {e : ι → V} [DecidableEq ι] {X X' Y : ι → ℝ}

/-- Pointwise estimates to be supplied from the coefficient bounds.
b is the reciprocal elapsed time. -/
structure TestBounds (D : Data V) (J : V →ₗ[ℝ] V) (g : Form V) (b C : ℝ) : Prop where
  nonneg : 0 ≤ C
  lower : ∀ w z, g w w = 1 → -C * (1 + Real.sqrt (g z z)) ≤ D.pair J w z
  upper : ∀ w z, g w w = 1 → D.pair J w z ≤ C * (1 + b + g z z)
  spatial : ∀ w v, g w w = 1 → g v v = 1 → paired J (D.B w) v v ≤ C

namespace TestBounds

omit [DecidableEq ι] in
theorem trA (a : TestBounds D J g b C) (he : ∀ i, g (e i) (e i) = 1) (z : V) :
    tr e (paired J (D.shiftM z)) ≤ Fintype.card ι * C * (1 + b + g z z) := by
  calc
    _ ≤ ∑ _i : ι, C * (1 + b + g z z) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Data.pair_shiftM]
      exact a.upper (e i) z (he i)
    _ = _ := by simp [mul_assoc]

omit [DecidableEq ι] in
theorem trB (a : TestBounds D J g b C) (he : ∀ i, g (e i) (e i) = 1) (hw : g w w = 1) :
    tr e (paired J (D.B w)) ≤ Fintype.card ι * C := by
  simpa only [tr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => a.spatial w (e i) hw (he i))

theorem weight (a : TestBounds D J g b C) (h : Euclidean g J) (hw : g w w = 1)
    (hd : ψ ≤ δ) (t : Touch D J g δ ψ w z) : ψ ≤ 2*C := by
  apply psi_le a.nonneg (h.nonneg z) hd
  have k := t.zero
  rw [perturbed,penalty,hw,mul_one] at k
  linarith only [a.lower w z hw,k]

theorem positive (a : TestBounds D J g b C) (h : Euclidean g J) (k : Compatible D J)
    (t : Touch D J g δ ψ w z) (hw : g w w = 1)
    (he : ∀ i j, g (e i) (e j) = if i = j then 1 else 0)
    (hj : SkewFrame e J) (hx : Represents e X w) (hx' : Represents e X' (J w))
    (hy : Represents e Y z)
    (hp : 0 < ψ) (hd : ψ * (1+b^2) ≤ δ) {H L dδ dψ : ℝ}
    (hh : H ≤ C * (1+b^2)) (hl : 27 * Fintype.card ι * C + 2*C < L)
    (hdδ : L*δ ≤ dδ + 2*b*δ) (hdψ : L*ψ ≤ dψ) :
    0 < D.exactBlock e X Y + D.exactBlock e X' Y +
      dδ + 2*b*δ + dψ*g z z - 2*ψ*H := by
  have he' (i) : g (e i) (e i) = 1 := by simp [he]
  have hcost := t.defect h k hp.le he hj hx hx' hy
  rw [hw,mul_one] at hcost
  have hpδ : ψ ≤ δ := by nlinarith only [hd,mul_nonneg hp.le (sq_nonneg b)]
  exact strict_heat _ a.nonneg (h.nonneg z) hp hd (a.weight h hw hpδ t)
    (a.trA he' z) (a.trB he' hw) hcost hh hl hdδ hdψ

end TestBounds
end AncientKRF.Harnack
