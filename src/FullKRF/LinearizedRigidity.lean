import FullKRF.LinearizedInvariant
import FullKRF.FullStabilizer
import FullKRF.RicciFlatTensor

/-! # Infinitesimal rigidity of Einstein symmetric curvature transverse to its orthogonal orbit -/
noncomputable section
namespace AncientKRF
namespace Paper
open LinearMap CurvatureTrace
namespace Rigidity

set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    {B : LinearMap.BilinForm ℝ V} {A D : Module.End ℝ V}
    {R T : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V}


variable [DecidableEq ι] [FiniteDimensional ℝ V] {c : ℝ}

theorem SymmetricData.infinitesimal (h : SymmetricData B R c) (hc : c ≠ 0)
    (e : Module.Basis ι ℝ V) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hp : ∀ v, v ≠ 0 → 0 < B v v)
    {H : LinearMap.BilinForm ℝ (Operator V)}
    (hp' : ∀ U, U ≠ 0 → 0 < H U U)
    (hs : ∀ X, Skew B X → ∀ U W, H (deriv X U) W = -H U (deriv X W))
    (ht : Algebraic B T) (hr : ∀ x y, trace ℝ V (ricEnd T x y) = 0)
    (hl : ∀ x y, deriv (R x y) T + deriv (T x y) R = 0)
    (ho : ∀ X, Skew B X → H T (deriv X R) = 0) : T = 0 := by
  have hh (x y : V) : Fixes T (R x y) ∧ Fixes R (T x y) :=
    separate_fixes hp' hs (h.skew x y) (ht.skew x y) (h.invariant x y) (hl x y) ho
  refine ht.zero_of_ricci ?_ e he hp hr
  intro x y
  apply span_fixes (R := R) (fun u v => (hh u v).1)
  exact h.stabilizer hc e he hp (ht.skew x y) (hh x y).2

end Rigidity

end Paper
end AncientKRF
end
