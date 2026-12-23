import KRFControl.Blocks

/-! # From unshifted coefficient bounds to bounds uniform near the origin of time. -/
noncomputable section
namespace AncientKRF.Harnack

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {D : Data V} {J : V →ₗ[ℝ] V} {g : Form V} {A b : ℝ}

structure RawBounds (D : Data V) (g : Form V) (b A : ℝ) : Prop where
  nonneg : 0 ≤ A
  temporal : ∀ w, g w w = 1 → -A ≤ D.M w w ∧ D.M w w ≤ A*(1+b)
  mixed : ∀ w v, g w w = 1 → |D.P w v w| ≤ A * Real.sqrt (g v v)
  spatial : ∀ w v, g w w = 1 → |D.K w v w v| ≤ A * g v v

theorem RawBounds.tests (r : RawBounds D g b A) (hb : 0 ≤ b) (h : Euclidean g J)
    (k : Compatible D J) (bk : ∀ w z, 0 ≤ D.K w z w z + D.K (J w) z (J w) z) :
    TestBounds D J g b (8*A) := by
  have c := r.nonneg
  refine ⟨by positivity,?_,?_,?_⟩
  · intro w z hw
    have hw' := (h.orth w w).trans hw
    unfold Data.pair Data.test
    linarith only [c, (r.temporal w hw).1, (r.temporal (J w) hw').1, bk w z,
      (abs_le.mp (r.mixed w z hw)).1,(abs_le.mp (r.mixed (J w) z hw')).1,
      mul_nonneg c (Real.sqrt_nonneg (g z z))]
  · intro w z hw
    have hw' := (h.orth w w).trans hw
    have a : Real.sqrt (g z z) ≤ 1 + g z z := by
      nlinarith [Real.sq_sqrt (h.nonneg z),sq_nonneg (Real.sqrt (g z z) - 1)]
    unfold Data.pair Data.test
    linarith only [c, (r.temporal w hw).2, (r.temporal (J w) hw').2,
      (abs_le.mp (r.mixed w z hw)).2,(abs_le.mp (r.mixed (J w) z hw')).2,
      (abs_le.mp (r.spatial w z hw)).2,(abs_le.mp (r.spatial (J w) z hw')).2,
      mul_le_mul_of_nonneg_left a c,mul_nonneg c hb,mul_nonneg c (h.nonneg z)]
  · intro w v hw hv
    change D.B w v v + twist J (D.B w) v v ≤ _
    rw [← D.rotated_B k]
    change D.K w v w v + D.K (J w) v (J w) v ≤ _
    have a := (abs_le.mp (r.spatial w v hw)).2
    have d := (abs_le.mp (r.spatial (J w) v ((h.orth w w).trans hw))).2
    rw [hv] at a d
    linarith

end AncientKRF.Harnack
