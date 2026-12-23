import FullKRF.TraceProjection

/-! # A linear choice of a preimage of the orthogonal projection onto a range -/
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


variable [FiniteDimensional ℝ V] {W : Type*} [AddCommGroup W] [Module ℝ W]

theorem normal_projection (hp : ∀ v, v ≠ 0 → 0 < B v v) (f : W →ₗ[ℝ] V) :
    ∃ L : V →ₗ[ℝ] W, ∀ u w, B (u - f (L u)) (f w) = 0 := by
  let H := LinearMap.range f
  let t := B.compl₁₂ H.subtype H.subtype
  have hi : Function.Injective t := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra h
    have h₀ : 0 < t x x := hp x.val (fun he => h (Subtype.ext he))
    rw [hx,LinearMap.zero_apply] at h₀
    exact lt_irrefl _ h₀
  have hd : Module.finrank ℝ H = Module.finrank ℝ (H →ₗ[ℝ] ℝ) :=
    Subspace.dual_finrank_eq.symm
  obtain ⟨g,hg⟩ := t.exists_rightInverse_of_surjective
    (range_eq_top.mpr ((injective_iff_surjective_of_finrank_eq_finrank hd).mp hi))
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let P : V →ₗ[ℝ] H := g.comp ((LinearMap.llcomp ℝ H V ℝ).flip H.subtype |>.comp B)
  refine ⟨s.comp P,?_⟩
  intro u w
  have hP : t (P u) = (B u).comp H.subtype :=
    DFunLike.congr_fun hg ((B u).comp H.subtype)
  have hS : f (s (P u)) = (P u).val := congrArg Subtype.val (DFunLike.congr_fun hs (P u))
  rw [LinearMap.comp_apply,hS,map_sub,LinearMap.sub_apply,sub_eq_zero]
  exact (DFunLike.congr_fun hP (f.rangeRestrict w)).symm

end Rigidity

end Paper
end AncientKRF
end
