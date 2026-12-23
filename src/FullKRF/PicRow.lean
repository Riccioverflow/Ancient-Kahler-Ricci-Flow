import FullKRF.PicSupport

/-! # First variation in the second generator of the plane -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

namespace Form
variable (R : Form ι) (α δ : ℝ) (z u v : Vec ι)

def pair : ℂ := R.eval (star z) (star u) z v + α * conj (z ⬝ᵥ u) * (z ⬝ᵥ v) +
    δ * (mass z : ℂ) * (star u ⬝ᵥ v)

theorem conjugate_pair : conj (R.pair α δ z u v) = R.pair α δ z v u := by
  have hs : conj (star u ⬝ᵥ v) = star v ⬝ᵥ u := (star_dotProduct v u).symm
  simp only [pair,map_add,map_mul,Complex.conj_ofReal,R.real,star_star,starRingEnd_self_apply,hs]
  rw [R.swap z u]
  ring

theorem pair_diagonal : R.pair α δ z u u = (R.test α δ z u : ℂ) := by
  unfold pair test
  push_cast
  rw [R.sec_cast,mass_cast,mass_cast,← Complex.conj_mul']
  ring

theorem pair_linear (y : Vec ι) (r : ℂ) :
    R.pair α δ z u (v + r • y) = R.pair α δ z u v + r * R.pair α δ z u y := by
  simp only [pair,R.add₄,R.smul₄,dotProduct_add,dotProduct_smul,smul_eq_mul]
  ring

variable {R α δ z} {w : Vec ι}

theorem pair_vanish (h : ∀ u, 0 ≤ R.test α δ z u) (he : R.test α δ z w = 0)
    (y : Vec ι) : R.pair α δ z y w = 0 := by
  by_contra hn
  let c := (-R.test α δ z y-1)/2
  let r := (c:ℂ) / R.pair α δ z y w
  let v := y + r • w
  have hr : r * R.pair α δ z y w = c := div_mul_cancel₀ _ hn
  have hd : R.pair α δ z v v = (R.test α δ z y : ℂ) + c + c := by
    rw [show R.pair α δ z v v = _ from R.pair_linear α δ z v y w r,
      ← R.conjugate_pair α δ z y v,← R.conjugate_pair α δ z w v,
      show R.pair α δ z y v = _ from R.pair_linear α δ z y y w r,
      show R.pair α δ z w v = _ from R.pair_linear α δ z w y w r,
      R.pair_diagonal,R.pair_diagonal,he,Complex.ofReal_zero,mul_zero,add_zero,
      map_add,R.conjugate_pair,hr,Complex.conj_ofReal,Complex.conj_ofReal]
  rw [R.pair_diagonal] at hd
  have hh := congrArg Complex.re hd
  simp only [Complex.add_re,Complex.ofReal_re,c] at hh
  linarith only [hh,h v]

theorem row (h : ∀ u, 0 ≤ R.test α δ z u) (he : R.test α δ z w = 0)
    (hu : mass z = 1) :
    R.eval (star z) (star w) z (star z) = -((α+δ:ℝ):ℂ) * conj (z ⬝ᵥ w) := by
  have hh := congrArg (starRingEnd ℂ) (pair_vanish h he (star z))
  rw [R.conjugate_pair,map_zero,pair,dotProduct_comm z (star z),← mass_cast,star_dotProduct_star,hu,
    Complex.ofReal_one,Complex.star_def] at hh
  rw [Complex.ofReal_add]
  linear_combination hh

end Form

end AncientKRF.Paper.Isotropic
end
