import FullKRF.AxisPower
import FullKRF.AxisPair

/-! # Uniqueness up to sign of the complex structure compatible with the real curvature rows -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
namespace AncientKRF.Paper.Isotropic
namespace ComplexStructure
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → V → V → V → ℝ} {P Q : Module.End ℝ V} {a b : V} {r : ℝ}

theorem Compatible.comm (hp : Compatible T P) (hq : Compatible T Q) (h : Positive T) :
    Compatible T (P.comp Q - Q.comp P) := by
  intro x y u v
  simp only [LinearMap.sub_apply,LinearMap.comp_apply]
  simp only [sub_eq_add_neg,
    h.alg.add_left,h.alg.add_two,neg₁ h.alg,neg₂ h.alg]
  rw [hp (Q x),hq x,hq (P x),hp x]
  ring

variable [FiniteDimensional ℝ V]

theorem Compatible.commute (hp : Compatible T P) (hs : Squares P)
    (hq : Compatible T Q) (h : Positive T) (hd : 3 ≤ Module.finrank ℝ V) (x : V) :
    P (Q x) = Q (P x) := by
  let L := P.comp Q - Q.comp P
  have hc : Compatible T L := hp.comm hq h
  have he : L (P x) = -P (L x) := by
    simp only [L,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,show ∀ y, P (P y) = -y from hs,map_neg]
    abel
  obtain ⟨s,hL⟩ := hc.power h
  have hw := hc.nonpos h hd hL
  by_contra hn
  have hx : x ≠ 0 := by intro hx; simp [hx] at hn
  have ha : L x ≠ 0 := sub_ne_zero.mpr hn
  have hh := hc.twice h hL x (P x) x (P x)
  rw [he,neg₂ h.alg,h.alg.pair_swap (L x) (P (L x)),neg_inj] at hh
  exact (hp.strict_bisec hs h hx ha).not_ge
    (hh.trans_le (mul_nonpos_of_nonpos_of_nonneg hw (h.nonneg _ _)))

theorem Compatible.unique (hp : Compatible T P) (hs : Squares P)
    (hq : Compatible T Q) (ht : Squares Q) (h : Positive T)
    (hd : 3 ≤ Module.finrank ℝ V) : Q = P ∨ Q = -P := by
  have he (x y u v : V) : T (P.comp Q x) y u v = T x (P.comp Q y) u v := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hp (Q x),hq x,
      hp.commute hs hq h hd y,neg_neg]
  obtain ⟨s,hs'⟩ := h.scalar he
  have hv (x : V) : Q x = (-s) • P x := by
    have hh := congrArg P (hs' x)
    rw [LinearMap.comp_apply,hs,map_smul] at hh
    rw [neg_smul,← hh,neg_neg]
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  have hm := ht x
  rw [hv (Q x),hv x,map_smul,hs,smul_smul,neg_mul_neg,smul_neg,neg_inj] at hm
  have hh : s^2 = 1 := by
    rw [sq]
    exact (smul_left_injective ℝ hx) (hm.trans (one_smul ℝ x).symm)
  rcases sq_eq_one_iff.mp hh with h₁|h₁
  · right; ext y; simp [hv,h₁]
  · left; ext y; simp [hv,h₁]

end ComplexStructure
end AncientKRF.Paper.Isotropic
end
