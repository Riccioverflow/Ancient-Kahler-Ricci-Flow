import KRFRank.HolMaximum

/-! # Jacobi forms on a complex line and the bisectional form -/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 1400000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)

include h hom

def sectionRow (u v : V) : V →ₗ[ℝ] ℝ where
  toFun w := T u v u w
  map_add' a b := by
    rw [h.pair u v u (a+b),h.add₂,h.pair u a u v,h.pair u b u v]
  map_smul' a w := by
    rw [h.pair u v u (a • w),h.smul_second hom,h.pair u w u v]
    rfl

def bisectionRow (u v : V) : V →ₗ[ℝ] ℝ where
  toFun w := T u (J u) v (J w)
  map_add' a b := by
    rw [map_add,h.pair u (J u) v (J a + J b),h.add₂,h.pair v (J a) u (J u),h.pair v (J b) u (J u)]
  map_smul' a w := by
    rw [map_smul,h.pair u (J u) v (a • J w),h.smul_second hom,h.pair v (J w) u (J u)]
    rfl

theorem bisectionRow_symm (u v w : V) :
    h.bisectionRow hom u v w = h.bisectionRow hom u w v := by
  change T u (J u) v (J w) = T u (J u) w (J v)
  rw [h.pair u (J u) v,h.exchange w v,h.pair]

theorem bisectionRow_J (u v w : V) :
    h.bisectionRow hom u (J v) w = -h.bisectionRow hom u v (J w) := by
  change T u (J u) (J v) (J w) = -T u (J u) v (J (J w))
  rw [h.moveJ_last]

theorem bisectionRow_split (u v w : V) :
    h.bisectionRow hom u v w = T u v u w + T u (J v) u (J w) := by
  have t := h.cyclic u (J u) v (J w)
  rw [h.moveJ u v,h.last_invariant v u,h.skew v u] at t
  change T u (J u) v (J w) = _
  linarith only [t]

theorem bisectionRow_diag (u v : V) : h.bisectionRow hom u v v = bisec T J u v := rfl

theorem bisectionRow_self (u w : V) :
    h.bisectionRow hom u u w = T u (J u) u (J w) := rfl


end AncientKRF.KahlerIdentities
end
