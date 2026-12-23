import FullKRF.EinsteinBack

/-! # The direction space of an affine curvature orbit -/
noncomputable section
namespace AncientKRF
namespace Paper
open CurvatureTrace Rigidity
set_option maxHeartbeats 630000
variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*} [Fintype ι]
namespace Einstein


def directions (K : Set (Operator V)) : Submodule ℝ (Operator V) :=
  Submodule.span ℝ {T | ∃ R ∈ K, ∃ S ∈ K, T = R-S}

variable {K : Set (Operator V)} {R S T : Operator V}

theorem in_directions (hr : R ∈ K) (hs : S ∈ K) : R-S ∈ directions K :=
  Submodule.subset_span ⟨R,hr,S,hs,rfl⟩

theorem directions_le (K : Set (Operator V)) : directions K ≤ Submodule.span ℝ K := by
  apply Submodule.span_le.mpr
  rintro _ ⟨R,hR,S,hS,rfl⟩
  exact Submodule.sub_mem _ (Submodule.subset_span hR) (Submodule.subset_span hS)

theorem directions_back (A : V ≃ₗ[ℝ] V) (ha : ∀ T ∈ K, back A T ∈ K)
    (h : T ∈ directions K) : back A T ∈ directions K := by
  apply back_span A h
  rintro _ ⟨R,hR,S,hS,rfl⟩
  rw [map_sub]
  exact in_directions (ha _ hR) (ha _ hS)

theorem constant (f : Operator V →ₗ[ℝ] W) {w : W} (hc : ∀ R ∈ K, f R = w)
    (h : T ∈ directions K) : f T = 0 := by
  have hl : directions K ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨R,hR,S,hS,rfl⟩
    change f (R-S) = 0
    rw [map_sub,hc R hR,hc S hS,sub_self]
  exact hl h

theorem orth_unique {C : LinearMap.BilinForm ℝ V} {x y : V} {U : Submodule ℝ V}
    (hp : ∀ v, v ≠ 0 → 0 < C v v) (hs : x-y ∈ U)
    (hx : ∀ a ∈ U, C x a = 0) (hy : ∀ a ∈ U, C y a = 0) : x = y := by
  by_contra hn
  have hh := hp _ (sub_ne_zero.mpr hn)
  rw [map_sub C,LinearMap.sub_apply,hx _ hs,hy _ hs,sub_self] at hh
  exact lt_irrefl _ hh

end Einstein

end Paper
end AncientKRF
end
