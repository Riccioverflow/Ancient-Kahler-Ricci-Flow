import KRFHarnack.Wedge

/-! # Simple tester contractions before summing over the two free indices. -/
noncomputable section
namespace AncientKRF.Harnack
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {ι : Type*} [Fintype ι]
  {e : ι → V} {x y : V} {X Y : ι → ℝ}

theorem prod_linear (f g : V →ₗ[ℝ] ℝ) :
    SeparatelyLinear (fun a b => f a * g b) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intros <;> simp [add_mul,mul_add,mul_assoc,mul_left_comm]

theorem mixed_sum (hx : Represents e X x) (hy : Represents e Y y)
    (A : Form V) (f : V →ₗ[ℝ] ℝ) :
    (∑ a, ∑ b, ∑ c, A (e a) (e c) * f (e b) * wedge X Y a b * X c) =
      (A x x * f y - A y x * f x) / 2 := by
  have t := wedge_sum hx hy _ (prod_linear (A.flip x) f)
  refine Eq.trans ?_ t
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have u := hx.apply (A (e a)) (map_add _) (fun r v => map_smul _ r v)
  change _ = A (e a) x * f (e b) * wedge X Y a b
  rw [← u, Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun c _ => by ring)

theorem square_sum (hx : Represents e X x) (hy : Represents e Y y)
    (A B : Form V) :
    (∑ a, ∑ b, ∑ c, ∑ d,
      A (e a) (e c) * B (e b) (e d) * wedge X Y a b * wedge X Y c d) =
      (A x x * B y y - A y x * B x y - (A x y * B y x - A y y * B x x)) / 4 := by
  let f : V → V → ℝ := fun a b => (A a x * B b y - A a y * B b x) / 2
  have bil : SeparatelyLinear f := by
    unfold f
    refine ⟨?_,?_,?_,?_⟩ <;> intros <;>
      simp only [map_add,map_smul,LinearMap.smul_apply,smul_eq_mul,LinearMap.add_apply] <;> ring
  have t := wedge_sum hx hy f bil
  refine Eq.trans ?_ (t.trans (by unfold f; ring))
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have u := wedge_sum hx hy _ (prod_linear (A (e a)) (B (e b)))
  change _ = f (e a) (e b) at u
  rw [← u, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun d _ => by ring)

end AncientKRF.Harnack
