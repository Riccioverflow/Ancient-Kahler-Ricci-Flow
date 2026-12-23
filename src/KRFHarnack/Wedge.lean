import KRFHarnack.Shift

/-! # Evaluation on a simple skew tester. -/
noncomputable section
namespace AncientKRF.Harnack
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {ι : Type*} [Fintype ι]
  {e : ι → V} {x y : V} {X Y : ι → ℝ}

def wedge (X Y : ι → ℝ) (i j : ι) : ℝ := (X i * Y j - Y i * X j) / 2

def Represents (e : ι → V) (X : ι → ℝ) (x : V) : Prop :=
  (∑ i, X i • e i) = x

theorem Represents.apply (hx : Represents e X x) (f : V → ℝ)
    (a : ∀ u v, f (u+v) = f u + f v)
    (b : ∀ (r : ℝ) (u : V), f (r • u) = r * f u) :
    ∑ i, f (e i) * X i = f x := by
  let F : V →ₗ[ℝ] ℝ := { toFun := f, map_add' := a, map_smul' := b }
  have m := congrArg F hx
  rw [map_sum] at m
  simp only [map_smul,smul_eq_mul] at m
  exact (Finset.sum_congr rfl (fun i _ => mul_comm (f (e i)) (X i))).trans m

def SeparatelyLinear (f : V → V → ℝ) : Prop :=
  (∀ u v w, f (u+v) w = f u w + f v w) ∧
  (∀ (r : ℝ) u w, f (r • u) w = r * f u w) ∧
  (∀ u v w, f u (v+w) = f u v + f u w) ∧
  (∀ (r : ℝ) u w, f u (r • w) = r * f u w)

theorem bilinear_sum (hx : Represents e X x) (hy : Represents e Y y)
    (f : V → V → ℝ) (b : SeparatelyLinear f) :
    ∑ i, ∑ j, f (e i) (e j) * X i * Y j = f x y := by
  rw [← hx.apply (fun u => f u y) (fun u v => b.1 u v y) (fun r u => b.2.1 r u y)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hy.apply (f (e i)) (b.2.2.1 _) (fun r w => b.2.2.2 r _ w), Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem wedge_sum (hx : Represents e X x) (hy : Represents e Y y)
    (f : V → V → ℝ) (b : SeparatelyLinear f) :
    ∑ i, ∑ j, f (e i) (e j) * wedge X Y i j = (f x y - f y x) / 2 := by
  rw [← bilinear_sum hx hy f b, ← bilinear_sum hy hx f b]
  simp only [← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold wedge
  ring

end AncientKRF.Harnack
