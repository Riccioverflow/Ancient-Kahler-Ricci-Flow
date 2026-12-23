import FullKRF.TraceBound
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Orthogonal projection onto a space of skew endomorphisms using negative trace -/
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


variable [FiniteDimensional ℝ V]

theorem project_form (H : Submodule ℝ V)
    (hp : ∀ v : H, v ≠ 0 → 0 < B v.val v.val) (u : V) :
    ∃ w ∈ H, ∀ z ∈ H, B (u-w) z = 0 := by
  let L := B.compl₁₂ H.subtype H.subtype
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra h
    have h₀ : 0 < L x x := hp x h
    rw [hx,LinearMap.zero_apply] at h₀
    exact lt_irrefl _ h₀
  have hd : Module.finrank ℝ H = Module.finrank ℝ (H →ₗ[ℝ] ℝ) :=
    Subspace.dual_finrank_eq.symm
  obtain ⟨v,hv⟩ := (injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
    ((B u).comp H.subtype)
  refine ⟨v,v.property,?_⟩
  intro z hz
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
  exact (DFunLike.congr_fun hv ⟨z,hz⟩).symm

variable [DecidableEq ι]

theorem trace_projection (H : Submodule ℝ (Module.End ℝ V))
    (e : Module.Basis ι ℝ V) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hp : ∀ v, v ≠ 0 → 0 < B v v) (hs : ∀ Z : H, Skew B Z.val)
    (A : Module.End ℝ V) :
    ∃ C ∈ H, ∀ D ∈ H, trace ℝ V ((A-C) * D) = 0 := by
  let F : LinearMap.BilinForm ℝ (Module.End ℝ V) := -((LinearMap.llcomp ℝ V V V).compr₂ (trace ℝ V))
  obtain ⟨C,hc,ho⟩ := project_form (B := F) H (pairing_pos B H e he hp hs) A
  exact ⟨C,hc,fun D hd => neg_eq_zero.mp (ho D hd)⟩

end Rigidity

end Paper
end AncientKRF
end
