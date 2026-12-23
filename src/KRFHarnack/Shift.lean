import KRFHarnack.BlockData

/-! # Moving the temporal direction by a spatial vector. -/
noncomputable section
namespace AncientKRF.Harnack
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
namespace Data
variable (D : Data V)

def shiftP (v : V) : Tri V :=
  D.P - (LinearMap.lflip : Form V ≃ₗ[ℝ] Form V).toLinearMap.comp (D.K v).flip

theorem shiftP_apply (v a b c : V) :
    D.shiftP v a b c = D.P a b c + D.K a b c v := by
  change D.P a b c - D.K v c a b = _
  rw [D.skew v c,D.exchange c v,sub_neg_eq_add]

def shiftM (v : V) : Form V := D.M - D.P v - (D.P v).flip + D.B v

theorem shiftM_apply (v a b : V) :
    D.shiftM v a b = D.M a b + D.P a v b + D.P b v a + D.K a v b v := by
  change D.M a b - D.P v a b - D.P v b a + D.K v a v b = _
  rw [D.skewP v a,D.skewP v b,D.skew v a,D.last_skew a v v b]
  ring

def shift (v : V) : Data V where
  K := D.K
  P := D.shiftP v
  M := D.shiftM v
  skew := D.skew
  exchange := D.exchange
  cyc := D.cyc
  skewP a b c := by
    rw [shiftP_apply,shiftP_apply,D.skewP a b,D.skew a b]
    ring
  cycP a b c := by
    rw [shiftP_apply,shiftP_apply,shiftP_apply]
    linarith [D.cycP a b c,D.cyc a b c v]
  symm a b := by
    rw [shiftM_apply,shiftM_apply,D.symm a b,D.exchange a v b v]
    ring

theorem shift_compatible {J : V →ₗ[ℝ] V} (h : Compatible D J) (v : V) :
    Compatible (D.shift v) J := by
  refine ⟨h.square,h.spatial,?_⟩
  intro a b c
  change D.shiftP v (J a) (J b) c = D.shiftP v a b c
  rw [shiftP_apply,shiftP_apply,h.spatial,h.time]

theorem shift_test (v w z : V) : (D.shift v).test w z = D.test w (v + z) := by
  change D.shiftM v w w + 2 * D.shiftP v w z w + D.K w z w z = _
  rw [shiftM_apply,shiftP_apply]
  simp only [test,map_add,LinearMap.add_apply]
  rw [D.exchange w z w v]
  ring

theorem shift_pair (J : V →ₗ[ℝ] V) (v w z : V) :
    (D.shift v).pair J w z = D.pair J w (v + z) := by
  rw [pair,shift_test,shift_test]
  rfl

end Data
end AncientKRF.Harnack
