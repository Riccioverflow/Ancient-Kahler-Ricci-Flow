import KRFRank.SprayFrame

/-! # Uniform graph injectivity and surjectivity near a central sphere -/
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
  {A : Space F →L[ℝ] E} {J B : E →L[ℝ] E}


/-- Openness of surjectivity, allowing the target linear coordinates to vary. -/
theorem surjective_near {L : F →L[ℝ] E} (h : Surjective L) :
    ∀ᶠ R : F →L[ℝ] E in 𝓝 L, Surjective R := by
  have hc : ContinuousAt (fun R : F →L[ℝ] E => R.comp (ContinuousLinearMap.adjoint L)) L :=
    continuousAt_id.clm_comp continuousAt_const
  filter_upwards [hc.eventually (gram_invertible h).eventually_nhds] with R hR
  obtain ⟨e,he⟩ := hR
  have hs : Surjective (R.comp (ContinuousLinearMap.adjoint L)) := by rw [← he]; exact e.surjective
  intro x
  obtain ⟨y,hy⟩ := hs x
  exact ⟨_,show R (ContinuousLinearMap.adjoint L y) = x from hy⟩

open Metric
variable [FiniteDimensional ℝ F]

omit [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℝ E] in
theorem injective_small (hu : Injective (fun v : ℂ => A (v,0))) :
    ∀ᶠ a : (Space F →L[ℝ] E) × ℝ in 𝓝 (A,0),
      ∀ p : ℂ →L[ℝ] F, ‖p‖ ≤ 1 → Injective (fun v : ℂ => a.1 (v,a.2 • p v)) := by
  let : ProperSpace (ℂ →L[ℝ] F) := FiniteDimensional.proper ℝ _
  let K := closedBall (0 : ℂ →L[ℝ] F) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  let G := fun x : ((Space F →L[ℝ] E) × ℝ) × (ℂ →L[ℝ] F) =>
    x.1.1.comp (liftGraph (x.1.2 • x.2))
  have hc : Continuous G := by
    have he (p : ℂ →L[ℝ] F) : liftGraph p = ContinuousLinearMap.inl ℝ ℂ F +
        (ContinuousLinearMap.inr ℝ ℂ F).comp p := by
      apply ContinuousLinearMap.ext
      intro z
      change (z,p z) = (z+0,0+p z)
      rw [add_zero,zero_add]
    unfold G
    simp only [he]
    fun_prop
  have he : ∀ᶠ x in 𝓝 (A,(0:ℝ)) ×ˢ 𝓝ˢ K, Injective (G x) := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro p _
    rw [← nhds_prod_eq]
    apply hc.continuousAt.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem ?_)
    change Injective (G ((A,0),p))
    simp only [G,zero_smul]
    exact hu
  filter_upwards [he.curry] with a ha p hp
  exact ha.self_of_nhdsSet p (mem_closedBall_zero_iff.mpr hp)

end AncientKRF.Sphere.Dolbeault
end
