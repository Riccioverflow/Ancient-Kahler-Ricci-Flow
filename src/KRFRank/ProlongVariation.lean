import KRFRank.Prolongation
import DifferentialGeometry.Analysis.Calculus.LocalExtrema
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # A second variation bound for homogeneous vector fields -/
noncomputable section
open scoped ContDiff Topology
open Set Filter
namespace AncientKRF.Holonomy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false

local notation "EndV" => V →L[ℝ] V
local notation "df" => fderiv ℝ
variable {L : Submodule ℝ (V →L[ℝ] V)} {d r : ℕ} {P Q : V → V}

local notation "Form" => V →L[ℝ] V →L[ℝ] ℝ
variable {G : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] V} {x u y : V}

omit [FiniteDimensional ℝ V] in
private theorem second_estimate {f v : ℝ → V} {a : V} {b c : ℝ}
    (hs : ∀ p q, G p q = G q p) (hf : ∀ t, HasDerivAt f (v t) t)
    (hv : HasDerivAt v a 0)
    (hb : ∀ t : ℝ, G (f t) (f t) ≤ c * (1 + t^2*b)^(d+1))
    (he : G (f 0) (f 0) = c) :
    G (v 0) (v 0) + G (f 0) a ≤ c * ((d:ℝ)+1) * b := by
  let w := fun t : ℝ => G (f t) (f t) - c * (1 + t^2*b)^(d+1)
  have hm : IsLocalMax w 0 := by
    filter_upwards with t
    simpa only [w,he,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,one_pow,mul_one,
      sub_self,sub_nonpos] using hb t
  let w' := fun t : ℝ => 2 * G (f t) (v t) -
    c * (((d:ℝ)+1) * (1 + t^2*b)^d * (2*t*b))
  have hw (t : ℝ) : HasDerivAt w (w' t) t := by
    have hk : HasDerivAt (fun s => G (f s) (f s)) (2 * G (f t) (v t)) t := by
      have hh := (G.hasFDerivAt.comp_hasDerivAt t (hf t)).clm_apply (hf t)
      simpa only [Function.comp_apply,hs (v t) (f t),two_mul] using hh
    have hl : HasDerivAt (fun s : ℝ => 1+s^2*b) (2*t*b) t := by
      simpa using (((hasDerivAt_id' t).fun_pow 2).mul_const b).const_add 1
    have hh := hk.sub ((hl.fun_pow (d+1)).const_mul c)
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] at hh
    exact hh
  have hr : HasDerivAt w' (2 * (G (v 0) (v 0) + G (f 0) a) -
      c * (((d:ℝ)+1) * (2*b))) 0 := by
    have hk := (G.hasFDerivAt.comp_hasDerivAt 0 (hf 0)).clm_apply hv
    have i := hasDerivAt_id' (0:ℝ)
    have hl := ((((i.fun_pow 2).mul_const b).const_add 1).fun_pow d).const_mul ((d:ℝ)+1)
    have hh := (hk.const_mul 2).sub ((hl.mul ((i.const_mul 2).mul_const b)).const_mul c)
    simp only [Nat.cast_ofNat,Function.comp_apply,zero_pow (by decide : 2 ≠ 0),zero_mul,
      add_zero,one_pow,mul_one,mul_zero,zero_add] at hh
    exact hh
  have hl := hm.deriv_deriv_nonpos (hw 0).continuousAt
  rw [show deriv w = w' from funext fun t => (hw t).deriv,hr.deriv] at hl
  linarith only [hl]

omit [FiniteDimensional ℝ V] in
theorem Prolong.estimate (h : Prolong L d P)
    (hs : ∀ p q, G p q = G q p) (hx : G x x = 1)
    (hp : ∀ y, G (P y) (P y) ≤ G (P x) (P x) * (G y y)^(d+1))
    (hu : G x u = 0) :
    G (df P x u) (df P x u) + G (P x) (df (df P) x u u) ≤
      G (P x) (P x) * ((d:ℝ)+1) * G u u := by
  let l := fun t : ℝ => x + t • u
  have hl (t : ℝ) : HasDerivAt l u t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const u).const_add x
  have he (t) : G (l t) (l t) = 1 + t^2 * G u u := by
    simp only [l,map_add,add_apply,map_smul,smul_apply,smul_eq_mul,hx,hs u x,hu]
    ring
  have hh := second_estimate (d := d) (b := G u u) (c := G (P x) (P x)) hs
    (fun t => (h.first (l t)).comp_hasDerivAt t (hl t))
    (((h.second (l 0)).comp_hasDerivAt 0 (hl 0)).clm_apply (hasDerivAt_const (0:ℝ) u))
    (fun t => by rw [← he]; exact hp (l t))
    (by simp [l])
  simpa [l] using hh

end AncientKRF.Holonomy
end
