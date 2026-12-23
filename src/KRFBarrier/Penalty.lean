import KRFHarnack.TraceNull

/-! # A product penalty for paired Kähler Harnack tests. -/
noncomputable section
namespace AncientKRF.Harnack
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure Euclidean (g : Form V) (J : V →ₗ[ℝ] V) : Prop where
  comm : ∀ w u, g w u = g u w
  nonneg : ∀ w, 0 ≤ g w w
  orth : ∀ w u, g (J w) (J u) = g w u

def penalty (g : Form V) (δ ψ : ℝ) (w z : V) : ℝ := (δ + ψ * g z z) * g w w

def penaltySecond (g : Form V) (δ ψ : ℝ) (w z u v : V) : ℝ :=
  (δ + ψ * g z z) * g u u + ψ * g w w * g v v + 4 * ψ * g w u * g z v

variable {g : Form V} {J : V →ₗ[ℝ] V}

theorem even_penalty (h : Euclidean g J) (δ ψ : ℝ) (w z u v : V) (t : ℝ) :
    penalty g δ ψ (w + t • u) (z + t • v) +
      penalty g δ ψ (w + (-t) • u) (z + (-t) • v) =
      2 * penalty g δ ψ w z + 2 * t^2 * (penaltySecond g δ ψ w z u v +
        t^2 * (ψ * g u u * g v v)) := by
  simp only [penalty,penaltySecond,map_add,map_smul,LinearMap.smul_apply,
    LinearMap.add_apply,smul_eq_mul,h.comm u w,h.comm v z]
  ring

theorem Euclidean.cauchy (h : Euclidean g J) (w u : V) :
    g w u ^ 2 ≤ g w w * g u u := by
  have q (t : ℝ) : 0 ≤ g w w * (t*t) + 2 * g w u * t + g u u := by
    have p := h.nonneg (t • w + u)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,h.comm u w] at p
    linarith only [p]
  have d := discrim_le_zero q
  unfold discrim at d
  linarith only [d]

theorem cross_bound (h : Euclidean g J) (w z u v : V) :
    2 * g w u * g z v ≤ g z z * g u u + g w w * g v v := by
  have a := mul_le_mul (h.cauchy w u) (h.cauchy z v)
    (sq_nonneg _) (mul_nonneg (h.nonneg _) (h.nonneg _))
  have b : 0 ≤ g z z * g u u + g w w * g v v :=
    add_nonneg (mul_nonneg (h.nonneg _) (h.nonneg _)) (mul_nonneg (h.nonneg _) (h.nonneg _))
  apply le_of_sq_le_sq _ b
  linarith only [a,sq_nonneg (g z z * g u u - g w w * g v v)]

theorem penaltySecond_le (h : Euclidean g J) (δ : ℝ) {ψ : ℝ} (hp : 0 ≤ ψ) (w z u v : V) :
    penaltySecond g δ ψ w z u v ≤
      (δ + 3 * ψ * g z z) * g u u + (3 * ψ * g w w) * g v v := by
  unfold penaltySecond
  linarith only [mul_le_mul_of_nonneg_left (cross_bound h w z u v) hp]

end AncientKRF.Harnack
