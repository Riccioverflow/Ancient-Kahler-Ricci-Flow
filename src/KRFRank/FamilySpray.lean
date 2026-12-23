import KRFRank.FamilyUniform
import KRFRank.SprayOverlap

/-! # Shrinking the parameter ball to get the projected graph conditions -/
noncomputable section
open Bundle Manifold Filter Set Function
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] InnerProductSpace.complexToReal
variable {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {J : TangentJ 𝓘(ℝ,E) M} {V : ℕ → TangentJ 𝓘(ℝ,E) M}
  {Φ Ψ : Space F → M} {x : Space F} {a : M}
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₃" => 𝓘(ℝ,Space F)
open DifferentialGeometry.Analysis.Calculus.MapConvergence

open Metric

variable [FiniteDimensional ℝ F]

omit [CompleteSpace F] [CompleteSpace E] [IsManifold I₁ ∞ M] in
theorem DominatingChart.spray (h : DominatingChart J Φ) (h' : DominatingChart J Ψ)
    (he : ∀ z, z ≠ 0 → ∀ y, Φ (z,y) = Ψ (invChart z,y))
    {r : ℝ} (hr : 0 < r)
    (ha : ∀ z : ℂ, ‖z‖ ≤ 4 → ∀ y : F, ‖y‖ ≤ 2 →
      RegularAtScale (sprayLinear (E := E) Φ (z,r • y)) r)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 4 → ∀ y : F, ‖y‖ ≤ 2 →
      RegularAtScale (sprayLinear (E := E) Ψ (z,r • y)) r) :
    Spray J (Φ ∘ scaleParam r) := by
  have hΦ : ContMDiff I₃ I₁ ∞ (Φ ∘ scaleParam r) :=
    h.regular.comp (scaleParam (F := F) r).contDiff.contMDiff
  have hΨ : ContMDiff I₃ I₁ ∞ (Ψ ∘ scaleParam r) :=
    h'.regular.comp (scaleParam (F := F) r).contDiff.contMDiff
  have hxy (z : ℂ) (hz : z ≠ 0) (y : F) :
      (Φ ∘ scaleParam r) (z,y) = (Ψ ∘ scaleParam r) (invChart z,y) := he z hz _
  have h₁ (z : ℂ) (y : F) (hy : ‖y‖ ≤ 2) :
      Surjective (vert (sprayLinear (E := E) Φ (z,r • y))) := by
    by_cases hz : ‖z‖ ≤ 4
    · exact (ha z hz y hy).1
    obtain ⟨hn,_,hi,_⟩ := recip_basic (x := z) (by linarith)
    have hL : vert (sprayLinear (E := E) Φ (z,r • y)) =
        vert (sprayLinear (E := E) Ψ (invChart z,r • y)) := by
      apply ContinuousLinearMap.ext
      intro v
      have hv := spray_change_deriv (E := E) h'.regular he hn (r • y) (0,v)
      rw [changeFrame,mul_zero] at hv
      exact hv
    rw [hL]
    exact (hb (invChart z) (by linarith) y hy).1
  refine ⟨hΦ,?_,?_,?_,?_⟩
  · intro x _ v
    let R := sprayEnd J (Φ (scaleParam r x))
    change sprayLinear (E := E) (Φ ∘ scaleParam r) x (standard v) =
      R (sprayLinear (E := E) (Φ ∘ scaleParam r) x v)
    rw [sprayLinear_scale h.regular,sprayLinear_scale h.regular,scaleParam_complex]
    exact h.holomorphic _ _
  · rintro ⟨z,y⟩ hy u
    obtain ⟨v,hv⟩ := h₁ z y (mem_ball_zero_iff.mp hy.2).le u
    refine ⟨r⁻¹ • v,?_⟩
    change sprayLinear (E := E) (Φ ∘ scaleParam r) (z,y) (0,r⁻¹ • v) = u
    rw [sprayLinear_scale h.regular,scaleParam_apply,scaleParam_apply,smul_inv_smul₀ hr.ne']
    exact hv
  · intro z y hz hy p hp u v huv
    change sprayLinear (E := E) (Φ ∘ scaleParam r) (z,y) (liftGraph p u) =
      sprayLinear (E := E) (Φ ∘ scaleParam r) (z,y) (liftGraph p v) at huv
    rw [sprayLinear_scale h.regular,sprayLinear_scale h.regular] at huv
    exact (ha _ hz _ (hy.trans (by norm_num))).2 p hp huv
  let : ProperSpace F := FiniteDimensional.proper ℝ _
  let K := closedBall (0:ℂ) 4 ×ˢ closedBall (0:F) 2
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  refine ⟨_,(hk.image hΦ.continuous).union (hk.image hΨ.continuous),?_⟩
  rintro ⟨z,y⟩ hy
  have hm : y ∈ closedBall (0:F) 2 := ball_subset_closedBall hy.2
  by_cases hz : ‖z‖ ≤ 4
  · exact .inl ⟨(z,y),⟨mem_closedBall_zero_iff.mpr hz,hm⟩,rfl⟩
  obtain ⟨hn,_,hi,_⟩ := recip_basic (x := z) (by linarith)
  exact .inr ⟨(invChart z,y),⟨mem_closedBall_zero_iff.mpr (by linarith),hm⟩,(hxy z hn y).symm⟩

end AncientKRF.Sphere.Dolbeault
end
