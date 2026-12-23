import KRFRank.BisectionRow

/-! # Vertical contact inequalities for a perturbed holomorphic sectional maximum -/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 1400000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)

open Filter Set
open scoped Topology

private theorem first_perturb {a b c d e f p q : ℝ}
    (hp : ∀ᶠ r : ℝ in 𝓝 0, a + r^4*b + 2*r^2*c + 4*r^2*d + 4*r*e +
      4*r^3*f ≤ (a+r*p+r^2*q)*(1+r^2)^2) : 4*e = p := by
  have hm : IsLocalMax (fun r : ℝ => a + r^4*b + 2*r^2*c + 4*r^2*d + 4*r*e +
      4*r^3*f - (a+r*p+r^2*q)*(1+r^2)^2) 0 := by
    filter_upwards [hp] with r hr
    simpa only [zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero,one_pow,mul_one,sub_self,
      sub_nonpos] using hr
  have i := hasDerivAt_id' (0:ℝ)
  have j := i.pow 2
  have hd := (((i.mul_const p).const_add a).add (j.mul_const q)).mul ((j.const_add 1).pow 2)
  have he := hm.hasDerivAt_eq_zero
    ((((((((i.pow 4).mul_const b).const_add a).add ((j.const_mul 2).mul_const c)).add
       ((j.const_mul 4).mul_const d)).add ((i.const_mul 4).mul_const e)).add
       (((i.pow 3).const_mul 4).mul_const f)).sub hd)
  norm_num at he
  linarith only [he]

theorem second_perturb {a b c q : ℝ}
    (hp : ∀ᶠ r : ℝ in 𝓝 0, 4*a + 4*(r^4*b) + 16*(r^2*c) ≤ 4*((a+r^2*q)*(1+r^2)^2)) :
    c ≤ a/2 + q/4 := by
  let P (r : ℝ) := 4*a + 2*q - 8*c + r^2*(2*a+4*q-2*b) + 2*r^4*q
  have hP : Continuous P := by unfold P; fun_prop
  have hz : 0 ≤ P 0 := by
    apply ge_of_tendsto (hP.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    filter_upwards [mem_nhdsWithin_of_mem_nhds hp,self_mem_nhdsWithin] with r hr h₀
    apply nonneg_of_mul_nonneg_right _ (pow_pos (show (0:ℝ) < r from h₀) 2)
    unfold P
    linarith only [hr]
  unfold P at hz
  linarith only [hz]

include h hom
theorem mixed_perturb {x y : V} {p q : ℝ}
    (hp : ∀ᶠ r : ℝ in 𝓝 0, bisec T J (x+r • y) (x+r • y) ≤
      (bisec T J x x+r*p+r^2*q)*(1+r^2)^2) :
    4*h.bisectionRow hom x x y = p := by
  simp_rw [h.hol_pencil hom] at hp
  exact first_perturb hp


end AncientKRF.KahlerIdentities
end
