import KRFHarnack.Simple

/-! # The four contractions in Hamilton's nonsquare reaction. -/
noncomputable section
namespace AncientKRF.Harnack.Data
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {ι : Type*} [Fintype ι] (D : Data V)
  {e : ι → V} {x y : V} {X Y : ι → ℝ}

/-- Free spatial indices p,q. The remaining arguments are tester slots. -/
def strip (p q : V) : Form V := (D.K p).flip q

theorem strip_apply (p q a b : V) : D.strip p q a b = D.K a p b q := by
  change D.K p a q b = _
  rw [D.skew p a,D.last_skew a p q b,neg_neg]

theorem km (hx : Represents e X x) (p q : V) :
    (∑ i, ∑ j, D.K (e i) p (e j) q * D.M p q * X i * X j) =
      D.B x p q * D.M p q := by
  let f := fun a b => D.strip p q a b * D.M p q
  have h : SeparatelyLinear f := by
    unfold f
    refine ⟨?_,?_,?_,?_⟩ <;> intros <;>
      simp only [map_add,map_smul,LinearMap.smul_apply,smul_eq_mul,LinearMap.add_apply] <;> ring
  have a := bilinear_sum hx hx f h
  simp only [f,strip_apply] at a
  exact a

theorem pp (hx : Represents e X x) (p q : V) :
    (∑ i, ∑ j, D.P (e i) p q * D.P (e j) q p * X i * X j) =
      D.P x p q * D.P x q p := by
  let f := fun a b => D.P a p q * D.P b q p
  have h : SeparatelyLinear f := by
    unfold f
    refine ⟨?_,?_,?_,?_⟩ <;> intros <;>
      simp only [map_add,map_smul,LinearMap.smul_apply,smul_eq_mul,LinearMap.add_apply] <;> ring
  exact bilinear_sum hx hx f h

theorem kp (hx : Represents e X x) (hy : Represents e Y y) (p q : V) :
    (∑ a, ∑ b, ∑ c,
      D.K (e a) p (e c) q * D.P p (e b) q * wedge X Y a b * X c) =
      (D.B x p q * D.P p y q - D.K x q p y * D.P x p q) / 2 := by
  have a := mixed_sum hx hy (D.strip p q) ((D.P p).flip q)
  simp only [strip_apply,LinearMap.flip_apply] at a
  rw [D.exchange y p x q,D.last_skew x q y p,D.skewP p x, neg_mul_neg] at a
  exact a

theorem kk (hx : Represents e X x) (hy : Represents e Y y) (p q : V) :
    (∑ a, ∑ b, ∑ c, ∑ d,
      D.K (e a) p (e c) q * D.K (e b) p (e d) q * wedge X Y a b * wedge X Y c d) =
      (D.B x p q * D.B y p q - D.K x p q y * D.K x q p y) / 2 := by
  have a := square_sum hx hy (D.strip p q) (D.strip p q)
  simp only [strip_apply] at a
  rw [D.exchange y p x q,D.last_skew x q y p,D.last_skew x p y q] at a
  rw [a]
  change _ = (D.K x p x q * D.K y p y q - D.K x p q y * D.K x q p y) / 2
  ring

end AncientKRF.Harnack.Data
