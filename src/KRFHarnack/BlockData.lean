import KRFHarnack.Reaction

/-! # Spatial blocks of an algebraic curvature tensor with a time slot. -/
noncomputable section
namespace AncientKRF.Harnack
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

abbrev Tri (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] Form V
abbrev Four (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] Tri V

/-- K(i,j,k,l), P(i,j,k)=S(i,j,k,T), M(i,j)=S(i,T,j,T).
The time vector is a bookkeeping device, with no metric on its span. -/
structure Data (V : Type*) [AddCommGroup V] [Module ℝ V] where
  K : Four V
  P : Tri V
  M : Form V
  skew : ∀ a b c d, K a b c d = -K b a c d
  exchange : ∀ a b c d, K a b c d = K c d a b
  cyc : ∀ a b c d, K a b c d + K b c a d + K c a b d = 0
  skewP : ∀ a b c, P a b c = -P b a c
  cycP : ∀ a b c, P a b c + P b c a + P c a b = 0
  symm : ∀ a b, M a b = M b a

structure Compatible (D : Data V) (J : V →ₗ[ℝ] V) : Prop where
  square : ∀ x, J (J x) = -x
  spatial : ∀ a b c d, D.K (J a) (J b) c d = D.K a b c d
  time : ∀ a b c, D.P (J a) (J b) c = D.P a b c

namespace Data
variable (D : Data V)

theorem last_skew (a b c d : V) : D.K a b c d = -D.K a b d c := by
  rw [D.exchange a b c d,D.skew c d,D.exchange d c]

def test (w v : V) : ℝ := D.M w w + 2 * D.P w v w + D.K w v w v

def pair (J : V →ₗ[ℝ] V) (w v : V) : ℝ := D.test w v + D.test (J w) v

def B (w : V) : Form V := (D.K w).flip w

theorem B_symm (w x y : V) : D.B w x y = D.B w y x := D.exchange w x w y

/-- The mixed block is the negative of the temporal first-pair rotation
on replacing the direction by Jw. -/
theorem rotated_P {J : V →ₗ[ℝ] V} (h : Compatible D J) (w : V) :
    D.P (J w) = -leftJ J (D.P w) := by
  ext x y
  have a := h.time w (J x) y
  rw [h.square,map_neg,LinearMap.neg_apply] at a
  exact neg_eq_iff_eq_neg.mp a

theorem rotated_B {J : V →ₗ[ℝ] V} (h : Compatible D J) (w : V) :
    D.B (J w) = twist J (D.B w) := by
  ext x y
  change D.K (J w) x (J w) y = D.K w (J x) w (J y)
  have a := h.spatial w (J x) (J w) y
  have b := h.spatial w (J y) w (J x)
  rw [h.square,map_neg,LinearMap.neg_apply,LinearMap.neg_apply,D.exchange w] at a
  rw [h.square,map_neg,LinearMap.neg_apply,LinearMap.neg_apply,D.exchange w (J y)] at b
  linarith

theorem mixed_symm {J : V →ₗ[ℝ] V} (h : Compatible D J) (w x y : V) :
    mixed J (D.P w) x y = mixed J (D.P w) y x := by
  change D.P w x y - D.P w (J x) (J y) = D.P w y x - D.P w (J y) (J x)
  have a := D.cycP w x y
  have b := D.cycP w (J x) (J y)
  rw [D.skewP y w] at a
  rw [h.time,D.skewP (J y) w] at b
  linarith

end Data
end AncientKRF.Harnack
