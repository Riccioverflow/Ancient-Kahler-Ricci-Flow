import KRFBarrier.Strict

/-! # Applying component bounds to vectors in the tangent space. -/
noncomputable section
namespace AncientKRF.Harnack
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
  {e : ι → V} {X : ι → ℝ} {w : V} {r B : ℝ}

theorem Represents.bound (hw : Represents e X w) (hx : ∀ i, |X i| ≤ r)
    (f : V → ℝ) (ha : ∀ u v, f (u+v) = f u + f v)
    (hs : ∀ (s : ℝ) u, f (s • u) = s * f u) (hb : ∀ i, |f (e i)| ≤ B) :
    |f w| ≤ Fintype.card ι * (B*r) := by
  rw [← hw.apply f ha hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, B*r := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hb i) (hx i) (abs_nonneg _) ((abs_nonneg _).trans (hb i))
    _ = _ := by simp

def Controlled (e : ι → V) (w : V) (r : ℝ) : Prop :=
  ∃ X, Represents e X w ∧ ∀ i, |X i| ≤ r

theorem Controlled.bound (hw : Controlled e w r) (f : V → ℝ)
    (ha : ∀ u v, f (u+v) = f u + f v) (hs : ∀ (s : ℝ) u, f (s • u) = s * f u)
    (hb : ∀ i, |f (e i)| ≤ B) :
    |f w| ≤ Fintype.card ι * (B*r) := by
  obtain ⟨X,hX,hx⟩ := hw
  exact hX.bound hx f ha hs hb

theorem controlled_of_inner {g : Form V} {J : V →ₗ[ℝ] V}
    (h : Euclidean g J) (he : ∀ i, g (e i) (e i) = 1)
    (hw : Represents e (fun i => g w (e i)) w) :
    Controlled e w (Real.sqrt (g w w)) := by
  refine ⟨_,hw,fun i => ?_⟩
  have k := h.cauchy w (e i)
  rw [he,mul_one] at k
  exact Real.le_sqrt_of_sq_le (by rwa [sq_abs])

end AncientKRF.Harnack
