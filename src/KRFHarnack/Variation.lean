import KRFHarnack.Shift

/-! # Simultaneously varying both arguments of the paired expression. -/
noncomputable section
open Filter
open scoped Topology
namespace AncientKRF.Harnack

theorem quartic (a b : ℝ) (h : ∀ t : ℝ, 0 ≤ 2 * t^2 * (a + t^2 * b)) :
    0 ≤ a := by
  have lim : Tendsto (fun t : ℝ => a + t^2 * b) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    have e : Continuous (fun t : ℝ => a + t^2 * b) :=
      by fun_prop
    simpa using (e.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact nonneg_of_mul_nonneg_right (h t) (mul_pos (by norm_num) (pow_pos (show 0 < t from ht) _))

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
namespace Data
variable (D : Data V)

def second (w u v : V) : ℝ :=
  D.M u u + D.K w v w v + 2 * (D.P u v w + D.P w v u)

theorem even_test (w u v : V) (t : ℝ) :
    D.test (w+t • u) (t • v) + D.test (w+(-t) • u) ((-t) • v) =
      2 * D.test w 0 + 2 * t^2 * (D.second w u v + t^2 * D.K u v u v) := by
  simp only [test,second,map_add,map_smul,map_zero,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.zero_apply,smul_eq_mul]
  ring

def secondPair (J : V →ₗ[ℝ] V) (w u v : V) : ℝ :=
  D.second w u v + D.second (J w) (J u) v

theorem even_pair (J : V →ₗ[ℝ] V) (w u v : V) (t : ℝ) :
    D.pair J (w+t • u) (t • v) + D.pair J (w+(-t) • u) ((-t) • v) =
      2 * D.pair J w 0 + 2 * t^2 * (D.secondPair J w u v +
        t^2 * (D.K u v u v + D.K (J u) v (J u) v)) := by
  simp only [pair,secondPair,map_add,map_smul]
  linarith only [D.even_test w u v t,D.even_test (J w) (J u) v t]

theorem second_nonneg (J : V →ₗ[ℝ] V) (w : V)
    (h : ∀ a b, 0 ≤ D.pair J a b) (z : D.pair J w 0 = 0) (u v : V) :
    0 ≤ D.secondPair J w u v := by
  apply quartic _ (D.K u v u v + D.K (J u) v (J u) v)
  intro t
  have a := D.even_pair J w u v t
  rw [z,mul_zero,zero_add] at a
  rw [← a]
  exact add_nonneg (h _ _) (h _ _)

end Data
end AncientKRF.Harnack
