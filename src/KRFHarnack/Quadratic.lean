import KRFHarnack.Exact

/-! # The pinned block quadratic on a single wedge. -/
noncomputable section
namespace AncientKRF.Harnack
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.RicciFlow
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {ι : Type*} [Fintype ι] {e : ι → V} {x y : V} {X Y : ι → ℝ}

theorem linear_both (A : Form V) : SeparatelyLinear (fun a b => A a b) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intros <;> simp

theorem skew_sum (hx : Represents e X x) (hy : Represents e Y y)
    (f : V → V → ℝ) (b : SeparatelyLinear f) (s : ∀ a c, f a c = -f c a) :
    ∑ i, ∑ j, f (e i) (e j) * wedge X Y i j = f x y := by
  rw [wedge_sum hx hy f b,s y x]; ring

namespace Data
variable (D : Data V)

theorem k_sum (hx : Represents e X x) (hy : Represents e Y y) :
    (∑ a, ∑ b, ∑ c, ∑ d, D.K (e a) (e b) (e c) (e d) * wedge X Y a b * wedge X Y c d) =
      D.K x y x y := by
  refine Eq.trans ?_ (skew_sum hx hy (fun a b => D.K x y a b)
    (linear_both _) (D.last_skew x y))
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [D.exchange x y,← skew_sum hx hy (fun c d => D.K (e a) (e b) c d)
    (linear_both _) (D.last_skew _ _)]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

theorem p_sum (hx : Represents e X x) (hy : Represents e Y y) :
    (∑ a, ∑ b, ∑ c, D.P (e a) (e b) (e c) * (wedge X Y a b * X c + wedge X Y a b * X c)) =
      2 * D.P x y x := by
  let f := fun a b => D.P a b x
  have hf : SeparatelyLinear f := by
    refine ⟨?_,?_,?_,?_⟩ <;> intros <;> simp [f]
  have t := skew_sum hx hy f hf (fun a b => D.skewP a b x)
  unfold f at t
  rw [← t]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← hx.apply (D.P (e a) (e b)) (map_add _) (fun r v => map_smul _ r v)]
  simp only [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem quadratic (hx : Represents e X x) (hy : Represents e Y y) :
    hamiltonBlockQuadratic (fun i j k l => D.K (e i) (e j) (e k) (e l))
        (fun i j k => D.P (e i) (e j) (e k)) (fun i j => D.M (e i) (e j)) (wedge X Y) X =
      D.test x y := by
  unfold hamiltonBlockQuadratic hamiltonBlockPolarized test
  rw [D.k_sum hx hy, D.p_sum hx hy, bilinear_sum hx hx _ (linear_both D.M)]
  ring

end Data
end AncientKRF.Harnack
