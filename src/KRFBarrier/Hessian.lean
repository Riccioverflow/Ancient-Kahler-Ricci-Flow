import KRFBarrier.Penalty

/-! # Averaging the perturbed contact Hessian in the two complex directions. -/
noncomputable section
namespace AncientKRF.Harnack
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {g : Form V} {J : V →ₗ[ℝ] V} {D : Data V} {δ ψ : ℝ} {w z : V}

def perturbed (D : Data V) (J : V →ₗ[ℝ] V) (g : Form V) (δ ψ : ℝ) (w z : V) : ℝ :=
  D.pair J w z + penalty g δ ψ w z

structure Touch (D : Data V) (J : V →ₗ[ℝ] V) (g : Form V) (δ ψ : ℝ) (w z : V) : Prop where
  pos : ∀ x y, 0 ≤ perturbed D J g δ ψ x y
  zero : perturbed D J g δ ψ w z = 0

namespace Touch

theorem second (h : Euclidean g J) (a : Touch D J g δ ψ w z) (u v : V) :
    0 ≤ (D.shift z).secondPair J w u v + penaltySecond g δ ψ w z u v := by
  apply quartic _ (D.K u v u v + D.K (J u) v (J u) v + ψ * g u u * g v v)
  intro t
  have k := (D.shift z).even_pair J w u v t
  simp only [Data.shift_pair,add_zero, show (D.shift z).K = D.K from rfl] at k
  have b := add_nonneg (a.pos (w+t • u) (z+t • v)) (a.pos (w+(-t) • u) (z+(-t) • v))
  have c := a.zero
  unfold perturbed at b c
  linarith only [k,b,c,even_penalty h δ ψ w z u v t]

theorem second_le (h : Euclidean g J) (a : Touch D J g δ ψ w z)
    (hp : 0 ≤ ψ) (u v : V) :
    0 ≤ (D.shift z).secondPair J w u v +
      ((δ + 3 * ψ * g z z) * g u u + (3 * ψ * g w w) * g v v) :=
  (a.second h u v).trans (add_le_add_right (penaltySecond_le h δ hp w z u v) _)

theorem averaged (h : Euclidean g J) (k : Compatible D J)
    (a : Touch D J g δ ψ w z) (hp : 0 ≤ ψ) (v u : V) :
    0 ≤ (paired J (D.B w) + (3 * ψ * g w w) • g) v v +
      (paired J (D.shiftM z) + (δ + 3 * ψ * g z z) • g) u u +
      2 * mixed J (D.shiftP z w) v u := by
  have p := add_nonneg (a.second_le h hp u v) (a.second_le h hp (-(J u)) (J v))
  rw [add_add_add_comm,Data.averaged _ (D.shift_compatible k z)] at p
  simp only [map_neg,LinearMap.neg_apply,neg_neg,h.orth] at p
  change 0 ≤ 2 * (paired J (D.B w) v v + paired J (D.shiftM z) u u +
      2 * mixed J (D.shiftP z w) v u) + _ at p
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  linarith only [p]

end Touch
end AncientKRF.Harnack
