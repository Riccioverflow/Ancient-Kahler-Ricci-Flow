import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The orthogonal right inverse for redundant vertical parameters -/
noncomputable section
open Function ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 900000

variable {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {A : F →L[ℝ] E}

def orthRight (A : F →L[ℝ] E) : E →L[ℝ] F :=
  (adjoint A).comp (A.comp (adjoint A)).inverse

theorem gram_invertible (h : Surjective A) : (A.comp (adjoint A)).IsInvertible := by
  have ha : Injective (adjoint A) := by
    intro x y he
    apply ext_inner_right ℝ
    intro z
    obtain ⟨u,rfl⟩ := h z
    rw [← adjoint_inner_left,← adjoint_inner_left,he]
  let G := A.comp (adjoint A)
  have hi : Injective G := A.self_comp_adjoint_injective_iff.mpr ha
  have hs : Surjective G := (LinearMap.injective_iff_surjective (f := G.toLinearMap)).mp hi
  exact ⟨(LinearEquiv.ofBijective G.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem orthRight_apply (h : Surjective A) (x : E) :
    A (orthRight A x) = x := by
  exact ((gram_invertible h).inverse_apply_eq.mp (rfl : (A.comp (adjoint A)).inverse x = _)).symm

omit [FiniteDimensional ℝ E] in
theorem orthRight_inner (x : E) (w : F) (hw : A w = 0) :
    ⟪orthRight A x,w⟫ = 0 := by
  rw [orthRight,ContinuousLinearMap.comp_apply,adjoint_inner_left,hw,inner_zero_right]

theorem orthRight_unique (h : Surjective A) (x : E) {v : F}
    (hv : A v = x) (hp : ∀ w, A w = 0 → ⟪v,w⟫ = 0) : orthRight A x = v := by
  have hw : A (orthRight A x - v) = 0 := by rw [map_sub,orthRight_apply h,hv,sub_self]
  apply sub_eq_zero.mp
  rw [← inner_self_eq_zero (𝕜 := ℝ),inner_sub_left,orthRight_inner x _ hw,hp _ hw,sub_zero]

theorem orthRight_change {L : E →L[ℝ] E} (h : Surjective A) (hl : Bijective L) (x : E) :
    orthRight (L.comp A) (L x) = orthRight A x := by
  refine orthRight_unique (A := L.comp A) (hl.surjective.comp h) _ ?_ ?_
  · rw [ContinuousLinearMap.comp_apply,orthRight_apply h]
  intro w hw
  exact orthRight_inner _ _ (hl.injective (hw.trans (map_zero L).symm))

omit [FiniteDimensional ℝ E] in
theorem smooth_adjoint : ContDiff ℝ ∞ (fun a : F →L[ℝ] E => adjoint a) := by
  let T : (F →L[ℝ] E) →L[ℝ] (E →L[ℝ] F) :=
    { toFun := adjoint
      map_add' := fun _ _ => map_add adjoint _ _
      map_smul' := fun r a => by simp
      cont := adjoint.continuous }
  exact T.contDiff

theorem orthRight_smooth (h : Surjective A) : ContDiffAt ℝ ∞ orthRight A := by
  have hc : ContDiffAt ℝ ∞ (fun a : F →L[ℝ] E => a.comp (adjoint a)) A :=
    contDiffAt_id.clm_comp smooth_adjoint.contDiffAt
  have hi : ContDiffAt ℝ ∞ (fun a : F →L[ℝ] E => (a.comp (adjoint a)).inverse) A :=
    ContDiffAt.comp (g := ContinuousLinearMap.inverse) A
      (gram_invertible h).contDiffAt_map_inverse hc
  exact smooth_adjoint.contDiffAt.clm_comp hi

end AncientKRF.Sphere.Dolbeault
end
