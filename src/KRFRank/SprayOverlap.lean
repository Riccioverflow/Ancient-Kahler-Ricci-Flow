import KRFRank.SprayFrame

/-! # Compatibility of the two lifts under the reciprocal transition -/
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

omit [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℝ E] [IsManifold I₁ ∞ M] in
theorem spray_change_deriv (hA : ContMDiff I₃ I₁ ∞ Φ)
    (he : ∀ z, z ≠ 0 → ∀ y, Ψ (z,y) = Φ (invChart z,y)) {w : ℂ}
    (hw : w ≠ 0) (y : F) (v : Space F) :
    (mfderiv I₃ I₁ Ψ (w,y) v : E) =
      mfderiv I₃ I₁ Φ (invChart w,y) (changeFrame (-(4/w^2)) v) := by
  let s := fun a : Space F => (invChart a.1,a.2)
  have hh : Ψ =ᶠ[𝓝 (w,y)] Φ ∘ s := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds (eventually_ne_nhds hw)] with b hb
    exact he b.1 hb b.2
  have hs := ((invChart_hasDeriv hw).complexToReal_fderiv.comp (w,y)
    hasFDerivAt_fst).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := (w,y)))
  change HasFDerivAt s _ _ at hs
  have hd := mfderiv_comp_apply (f := s) (w,y)
    ((hA (s (w,y))).mdifferentiableAt (by decide))
    hs.differentiableAt.mdifferentiableAt v
  rw [mfderiv_eq_fderiv,hs.fderiv] at hd
  let L (f : Space F → M) : Space F →L[ℝ] E := mfderiv I₃ I₁ f (w,y)
  have hl : L Ψ = L (Φ ∘ s) := hh.mfderiv_eq
  change L Ψ v = _
  rw [hl]
  exact hd

omit [IsManifold I₁ ∞ M] in
theorem spray_overlap (hA : ContMDiff I₃ I₁ ∞ Φ)
    (he : ∀ z, z ≠ 0 → ∀ y, Ψ (z,y) = Φ (invChart z,y)) (B : TangentJ I₁ M) :
    Overlap (sprayLift Φ B) (sprayLift Ψ B) := by
  intro w hw y _ v
  have hh := spray_change_deriv hA he hw y
  unfold sprayLift
  rw [he _ hw]
  exact lift_source_change (F := F) (E := E) (B := sprayEnd B (Φ (invChart w,y)))
    (A := sprayLinear Φ (invChart w,y)) (A' := sprayLinear Ψ (w,y))
    (a := -(4/w^2)) (fun u => (hh u).symm) v

end AncientKRF.Sphere.Dolbeault
end
