import FullKRF.CurvatureProjection
import FullKRF.NormalDirections

/-! # A nonzero Einstein constant excludes null factors and null vectors -/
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


variable {c : ℝ}

theorem SymmetricData.no_null (h : SymmetricData B R c) (hc : c ≠ 0)
    (hp : ∀ v, v ≠ 0 → 0 < B v v) {u : V} (hu : ∀ x z, R x u z = 0) : u = 0 := by
  have he : ricEnd R u u = 0 := by
    apply LinearMap.ext
    intro x
    rw [ricEnd_apply R h.alt,hu,LinearMap.zero_apply]
  have ht := h.ricci u u
  rw [he,map_zero] at ht
  by_contra hn
  exact (mul_ne_zero hc (hp _ hn).ne') ht.symm

theorem SymmetricData.nonflat [Nontrivial V] (h : SymmetricData B R c) (hc : c ≠ 0)
    (hp : ∀ v, v ≠ 0 → 0 < B v v) : R ≠ 0 := by
  obtain ⟨u,hu⟩ := exists_ne (0 : V)
  intro he
  exact hu (h.no_null hc hp (by rw [he]; simp))

theorem SymmetricData.flat_iff [Nontrivial V] [FiniteDimensional ℝ V] [DecidableEq ι]
    (h : SymmetricData B R c)
    (e : Module.Basis ι ℝ V) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hp : ∀ v, v ≠ 0 → 0 < B v v) : R = 0 ↔ c = 0 := by
  refine ⟨fun hz => Classical.byContradiction fun hn => h.nonflat hn hp hz,fun hc => ?_⟩
  exact h.toAlgebraic.zero_of_ricci h.invariant e he hp (fun x y => by rw [h.ricci,hc,zero_mul])

end Rigidity

end Paper
end AncientKRF
end
