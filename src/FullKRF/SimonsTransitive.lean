import FullKRF.SimonsCorners

/-! # Positive real sectional curvature implies transitivity, including mixed and diagonal directions -/
noncomputable section
namespace AncientKRF.Paper.Simons
open Rigidity CurvatureTrace
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "EndV" => Module.End ℝ V
local notation "𝓡" => Rigidity.Operator V
variable {H : Submodule ℝ (Module.End ℝ V)}
    {R T : Rigidity.Operator V} {A B : Module.End ℝ V} {x y z w : V}
    {U : Submodule ℝ (Rigidity.Operator V)} {E : Submodule ℝ V}

variable {P : Module.End ℝ V}

structure Transitive (H : Submodule ℝ EndV) : Prop extends System H where
  hit : ∀ ⦃x y : V⦄, x ≠ 0 → ⟪x,y⟫ = 0 → ∃ A ∈ H, A x = y

def SectionPositive (R : 𝓡) :=
  ∀ x y : V, x ≠ 0 → y ≠ 0 → ⟪x,y⟫ = 0 → ⟪R x y x,y⟫ < 0

theorem Transitive.inside (hs : Transitive H) (hp : MinimalProjection H P)
    (hx : P x = x) (hy : P y = y) (hn : x ≠ 0) (he : ⟪x,y⟫ = 0) :
    ∃ A, Inside H P A ∧ A x = y := by
  obtain ⟨A,ha,hh⟩ := hs.hit hn he
  exact ⟨_,hp.inside ha,by simp only [mul_apply_eq_comp,hx,hh,hy]⟩

theorem Transitive.across (hs : Transitive H) (hp : MinimalProjection H P)
    (hx : P x = x) (hy : P y = 0) (hn : x ≠ 0) :
    ∃ A, Across H P A ∧ A x = y := by
  have he : ⟪x,y⟫ = 0 := by
    have hh := hp.good.symm x y
    rwa [hx,hy,inner_zero_right] at hh
  obtain ⟨A,ha,hh⟩ := hs.hit hn he
  exact ⟨_,hp.across ha,by simp [hx,hh,hy]⟩

theorem MinimalProjection.vector (hp : MinimalProjection H P) : ∃ x, P x = x ∧ x ≠ 0 := by
  by_contra! he
  exact hp.nonzero (LinearMap.ext fun x => he _ (hp.proj x))

theorem MinimalProjection.outside (hp : MinimalProjection H P) (hn : P ≠ 1) :
    ∃ y, P y = 0 ∧ y ≠ 0 := by
  by_contra! he
  apply hn
  apply LinearMap.ext
  intro x
  exact (sub_eq_zero.mp (he (x - P x) (by rw [map_sub,hp.proj,sub_self]))).symm

theorem Curvature.transitive [FiniteDimensional ℝ V] (h : Curvature H R)
    (hs : System H) (hp : SectionPositive R) : Transitive H := by
  refine ⟨hs,fun x y hn ho => ?_⟩
  change y ∈ orbit H x
  rw [← Submodule.orthogonal_orthogonal (orbit H x)]
  intro v hv
  let r := ⟪x,v⟫ / ⟪x,x⟫
  have ht : v - r • x ∈ normal H x := (normal H x).sub_mem hv
    ((normal H x).smul_mem r (hs.self x))
  have he : ⟪x,v - r • x⟫ = 0 := by
    unfold r
    rw [inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ (real_inner_self_pos.mpr hn).ne',
      sub_self]
  have hm : v - r • x = 0 := by
    by_contra hw
    have hl := hp _ _ hn hw he
    rw [h.vanish ht,LinearMap.zero_apply,inner_zero_left] at hl
    exact lt_irrefl _ hl
  rw [sub_eq_zero.mp hm,real_inner_smul_left,ho,mul_zero]

end AncientKRF.Paper.Simons
end
