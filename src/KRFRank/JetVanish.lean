import KRFRank.KahlerJet

/-! # An irreducible algebra with an orthogonal pair forces the curvature jet to vanish -/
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

local notation "ActionV" => V → V → V →L[ℝ] V
variable {R : V → V → V →L[ℝ] V} {D : V → V → V → V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
theorem KahlerAction.recover (h : KahlerAction J R) (a b : V) :
    complexAction J R a b - complexAction J R b a = (2:ℝ) • R a b := by
  rw [complexAction,complexAction,h.exchange b a,h.skew b a,add_sub_add_right_eq_sub,
    sub_neg_eq_add,two_smul]

namespace KahlerJet
variable (h : KahlerJet J D)
include h

omit [FiniteDimensional ℝ V] in
theorem recover (hz : ∀ p a b, derivativeAction J D p a b = 0) (p a b : V) :
    D p a b = J * D (J p) a b := by
  have hh := congrArg₂ (· - ·) (sub_eq_zero.mp (hz p a b)) (sub_eq_zero.mp (hz p b a))
  rw [← mul_sub,(h.action p).recover,(h.action (J p)).recover,mul_smul_comm] at hh
  exact (smul_right_injective (V →L[ℝ] V) (show (2:ℝ) ≠ 0 by norm_num)) hh

omit [FiniteDimensional ℝ V] in
theorem zero_of_complex (m : Hermitian G J)
    (hs : ∀ p a b z w, G w (D p a b z) = -G z (D p a b w))
    (hz : ∀ p a b, derivativeAction J D p a b = 0) (p a b : V) : D p a b = 0 := by
  have he (z : V) : D p a b z = J (D (J p) a b z) :=
    DFunLike.congr_fun (h.recover hz p a b) z
  have hi (w z : V) : G w (D p a b z) = G z (D p a b w) := by
    rw [he z,← m.orth w _,m.square,map_neg,hs,neg_neg,(h.action (J p)).commute,← he]
  ext z
  have ht (w : V) : G w (D p a b z) = 0 := by
    linarith only [hi w z,hs p a b z w]
  change D p a b z = 0
  by_contra hn
  exact (m.pos _ hn).ne' (ht _)

theorem vanish (m : Hermitian G J) (hi : Irreducible L) (hl : CommutatorClosed L)
    (hj : ComplexLinear L J) (hc : ∀ A ∈ L, J * A ∈ L) (ht : QuadraticTest L)
    (hs : ∀ p a b z w, G w (D p a b z) = -G z (D p a b w))
    (hd : ∀ p a b, D p a b ∈ L)
    (hu : u ≠ 0) (hy : y ≠ 0) (he : ∀ B ∈ L, G y (B u) = 0) (p a b : V) :
    D p a b = 0 := by
  apply h.zero_of_complex m hs _ p a b
  intro r z w
  have hf (s v : V) : complexAction J (D s) v w ∈ L :=
    L.add_mem (hd s v w) (hc _ (hd s v _))
  have hm (s v : V) : h.tensor w s v ∈ L := L.sub_mem (hf s v) (hc _ (hf (J s) v))
  exact (h.symmetric w).vanishes hm hi hl hj m ht hu hy he (fun B hb => he _ (hc B hb)) r z

end KahlerJet

end AncientKRF.Holonomy
end
