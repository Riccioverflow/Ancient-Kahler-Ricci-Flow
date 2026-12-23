import KRFExperiment.Complex
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.BigOperators.Fin

/-!
# Flat, positive and negative curvature tests on a complex line

In a real orthonormal plane the tensor of Gaussian curvature k is the
product of the two oriented area forms times k. These tests use the
actual algebraic tensor, without assuming a bound or a scalar identity.
-/
namespace AncientKRF.Plane
noncomputable section

abbrev V := ℝ × ℝ

def rotation : V →ₗ[ℝ] V where
  toFun u := (-u.2, u.1)
  map_add' u v := by ext <;> simp; ring
  map_smul' c u := by ext <;> simp

def det (x y : V) : ℝ := x.1*y.2 - x.2*y.1
def tensor (k : ℝ) (u v z w : V) : ℝ := k * det u v * det z w
def e (i : Fin 2) : V := if i = 0 then (1,0) else (0,1)

theorem identities (k : ℝ) : KahlerIdentities (tensor k) rotation where
  square u := by ext <;> simp [rotation]
  add u v w y z := by simp [tensor,det]; ring
  skew u v y z := by unfold tensor det; ring
  pair u v y z := by unfold tensor; ring
  cyclic u v y z := by unfold tensor det; ring
  invariant u v y z := by change k * ((-u.2)*v.1 - u.1*(-v.2)) * det y z = k * (u.1*v.2 - u.2*v.1) * det y z; ring

theorem bisection (k : ℝ) (x y : V) :
    bisec (tensor k) rotation x y = k * (x.1^2+x.2^2) * (y.1^2+y.2^2) := by
  simp [bisec,rotation,tensor,det]
  ring

theorem sign_test (k : ℝ) : ComplexBK (tensor k) rotation ↔ 0 ≤ k := by
  rw [complexBK_iff (identities k)]
  constructor
  · intro h
    have a := h (1,0) (1,0)
    simpa [bisection] using a
  · intro hk x y
    rw [bisection]
    positivity

theorem scalar (k : ℝ) : mixedTrace (tensor k) e e = 2*k := by
  simp [mixedTrace,Fin.sum_univ_two,e,tensor,det]
  ring

theorem scalar_mixed (k : ℝ) : mixedTrace (tensor k) e (rotation ∘ e) = 2*k := by
  simp [mixedTrace,Fin.sum_univ_two,e,tensor,det,rotation]
  ring

theorem norm_square (k : ℝ) : frameNormSq (tensor k) e = 4*k^2 := by
  simp [frameNormSq,Fin.sum_univ_two,e,tensor,det]
  ring

theorem attained (k : ℝ) (hk : 0 ≤ k) :
    Real.sqrt (frameNormSq (tensor k) e) = mixedTrace (tensor k) e e := by
  rw [norm_square, scalar, show 4*k^2 = (2*k)^2 by ring, Real.sqrt_sq (by positivity)]

theorem check_bound (k : ℝ) (hk : 0 ≤ k) :
    Real.sqrt (frameNormSq (tensor k) e) ≤ 8 * (2*k) := by
  have bk := (complexBK_iff (identities k)).mp ((sign_test k).mpr hk)
  have r := frame_pinching (identities k) bk e (scalar k) (scalar_mixed k)
  norm_num at r
  exact r

end
end AncientKRF.Plane
