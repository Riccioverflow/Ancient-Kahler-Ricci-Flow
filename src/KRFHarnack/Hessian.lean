import KRFHarnack.Variation

/-! # The J-anti-invariant part of the mixed variation. -/
noncomputable section
namespace AncientKRF.Harnack
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {ι : Type*} [Fintype ι] {J : V →ₗ[ℝ] V}

theorem paired_symm (A : Form V) (s : ∀ u v, A u v = A v u) (u v : V) :
    paired J A u v = paired J A v u := by
  change A u v + A (J u) (J v) = A v u + A (J v) (J u)
  rw [s u v,s (J u) (J v)]

theorem paired_same (A : Form V) (h : ∀ x, J (J x) = -x) (v : V) :
    paired J A (J v) (J v) = paired J A v v := by
  change A (J v) (J v) + A (J (J v)) (J (J v)) = A v v + A (J v) (J v)
  simp [h,add_comm]

theorem mixed_opposite (A : Form V) (h : ∀ x, J (J x) = -x) (u v : V) :
    mixed J A (J u) (J v) = -mixed J A u v := by
  change A (J u) (J v) - A (J (J u)) (J (J v)) = -(A u v - A (J u) (J v))
  simp [h]

namespace Data
variable (D : Data V)

theorem mixed_term (w u v : V) :
    D.P u v w + D.P w v u = 2 * D.P w v u - D.P w u v := by
  have h := D.cycP w u v
  rw [D.skewP v w] at h
  linarith

theorem second_pair_apply (h : Compatible D J) (w u v : V) :
    D.secondPair J w u v = paired J (D.B w) v v + paired J D.M u u +
      4 * (mixed J (D.P w) v u - D.P w u v) := by
  have a : D.P (J w) v (J u) = -D.P w (J v) (J u) := by
    rw [D.rotated_P h w]
    rfl
  have b : D.K (J w) v (J w) v = D.K w (J v) w (J v) :=
    congrArg (fun X : Form V => X v v) (D.rotated_B h w)
  unfold secondPair second
  rw [D.mixed_term,D.mixed_term,a,b,h.time]
  simp only [paired, mixed,twist,B,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.compl₁₂_apply,LinearMap.flip_apply]
  ring

theorem averaged (h : Compatible D J) (w u v : V) :
    D.secondPair J w u v + D.secondPair J w (-(J u)) (J v) =
      2 * (paired J (D.B w) v v + paired J D.M u u + 2 * mixed J (D.P w) v u) := by
  rw [D.second_pair_apply h,D.second_pair_apply h,paired_same _ h.square]
  simp only [map_neg,LinearMap.neg_apply,neg_neg,paired_same _ h.square,
    mixed_opposite _ h.square]
  have a := D.mixed_symm h w u v
  have b : mixed J (D.P w) u v = D.P w u v - D.P w (J u) (J v) := rfl
  linarith

theorem null_reaction_zero_shift {e : ι → V} (hj : SkewFrame e J)
    (h : Compatible D J) (w : V) (pos : ∀ a b, 0 ≤ D.pair J a b)
    (z : D.pair J w 0 = 0) :
    0 ≤ reaction e D.M (D.B w) (D.P w) +
      reaction e D.M (D.B (J w)) (D.P (J w)) := by
  rw [D.rotated_B h,D.rotated_P h,pair_reaction hj h.square]
  apply difference_nonneg _ _ _ _ (paired_symm _ (D.B_symm w)) (paired_symm _ D.symm)
  intro v u
  have p := add_nonneg (D.second_nonneg J w pos z u v)
    (D.second_nonneg J w pos z (-(J u)) (J v))
  rw [D.averaged h] at p
  exact nonneg_of_mul_nonneg_right p (by norm_num)

theorem null_reaction {e : ι → V} (hj : SkewFrame e J)
    (h : Compatible D J) (w v : V) (pos : ∀ a b, 0 ≤ D.pair J a b)
    (z : D.pair J w v = 0) :
    0 ≤ reaction e (D.shiftM v) (D.B w) (D.shiftP v w) +
      reaction e (D.shiftM v) (D.B (J w)) (D.shiftP v (J w)) := by
  apply (D.shift v).null_reaction_zero_shift hj (D.shift_compatible h v) w
  · intro a b
    rw [D.shift_pair]
    exact pos _ _
  · rwa [D.shift_pair,add_zero]

end Data
end AncientKRF.Harnack
