import FullKRF.EinsteinDirections
import FullKRF.EinsteinPair

/-! # The orthogonal projection of zero onto an invariant affine curvature space -/
noncomputable section
namespace AncientKRF
namespace Paper
open CurvatureTrace Rigidity
set_option maxHeartbeats 630000
variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*} [Fintype ι]
namespace Einstein


variable {B : LinearMap.BilinForm ℝ V} [DecidableEq ι] [FiniteDimensional ℝ V]
    {K : Set (Operator V)} {R : Operator V}

theorem fixed_point (hR : R ∈ K) (e : Module.Basis ι ℝ V)
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hb : B.IsSymm) (hp : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ S : Operator V, R - S ∈ directions K ∧ S ∈ Submodule.span ℝ K ∧
    ∀ A : V ≃ₗ[ℝ] V, (∀ x y, B (A x) (A y) = B x y) →
      (∀ T ∈ K, back A T ∈ K) → (∀ T ∈ K, back A.symm T ∈ K) → back A S = S := by
  let C := innerForm e B
  have hh : ∀ v, v ≠ 0 → 0 < C v v := innerForm_pos e hp
  obtain ⟨u,hu,ho⟩ := project_form (B := C) (directions K)
    (fun v hv => hh v.val (fun h => hv (Subtype.ext h))) R
  let S := R-u
  have hS : R-S ∈ directions K := by unfold S; rwa [sub_sub_cancel]
  refine ⟨S,hS,(Submodule.span ℝ K).sub_mem (Submodule.subset_span hR)
    (directions_le _ hu),fun A hA ha hi => ?_⟩
  have h₁ := in_directions (ha _ hR) hR
  have h₂ := directions_back A ha hS
  rw [map_sub] at h₂
  have h₃ : back A S - S ∈ directions K := by
    rw [show back A S - S = (back A R - R) - (back A R - back A S) + (R-S) by abel]
    exact Submodule.add_mem _ (Submodule.sub_mem _ h₁ h₂) hS
  apply orth_unique hh h₃ _ ho
  intro T ht
  have hi' := ho _ (directions_back A.symm hi ht)
  have h := pairing_back e he hb A hA S (back A.symm T)
  rw [show back A (back A.symm T) = T from back_inv A.symm T] at h
  exact h.trans hi'

end Einstein

end Paper
end AncientKRF
end
