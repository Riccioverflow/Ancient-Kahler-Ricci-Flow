import KRFSphere.FrameRegular
import KRFSphere.GraphOverlap

/-! # Compatibility of computed matrices on the overlap of the two charts -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Calculus.MapConvergence

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {J : TangentJ 𝓘(ℝ,E) M} {V : ℕ → TangentJ 𝓘(ℝ,E) M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₃" => 𝓘(ℝ,Space F)
variable {A A' : Space F → M}

omit [FiniteDimensional ℝ E] [IsManifold I₁ ∞ M] in
theorem change_deriv (hA : ∀ y, IsLocalDiffeomorphAt I₃ I₁ ∞ A y)
    (he : ∀ z, z ≠ 0 → ∀ y, A' (z,y) = A (invChart z,y)) {w : ℂ}
    (hw : w ≠ 0) (y : F) (v : Space F) :
    (mfderiv I₃ I₁ A' (w,y) v : E) =
      mfderiv I₃ I₁ A (invChart w,y) (changeFrame (-(4/w^2)) v) := by
  let s := fun a : Space F => (invChart a.1,a.2)
  have hh : A' =ᶠ[𝓝 (w,y)] A ∘ s := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds (eventually_ne_nhds hw)] with b hb
    exact he b.1 hb b.2
  have hs := ((invChart_hasDeriv hw).complexToReal_fderiv.comp (w,y)
    hasFDerivAt_fst).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := (w,y)))
  change HasFDerivAt s _ _ at hs
  have hd := mfderiv_comp_apply (f := s) (w,y)
    ((hA (s (w,y))).contMDiffAt.mdifferentiableAt (by decide))
    hs.differentiableAt.mdifferentiableAt v
  rw [mfderiv_eq_fderiv,hs.fderiv] at hd
  let L (f : Space F → M) : Space F →L[ℝ] E := mfderiv I₃ I₁ f (w,y)
  have hl : L A' = L (A ∘ s) := hh.mfderiv_eq
  change L A' v = _
  rw [hl]
  exact hd

omit [IsManifold I₁ ∞ M] in
theorem readJ_overlap (hA : ∀ y, IsLocalDiffeomorphAt I₃ I₁ ∞ A y)
    (hA' : ∀ y, IsLocalDiffeomorphAt I₃ I₁ ∞ A' y)
    (he : ∀ z, z ≠ 0 → ∀ y, A' (z,y) = A (invChart z,y)) (J : TangentJ I₁ M) :
    Overlap (readJ A J) (readJ A' J) := by
  intro w hw y _ v
  let K (x : M) : E →ₗ[ℝ] E := J x
  let d : Space F →L[ℝ] E := mfderiv I₃ I₁ A (invChart w,y)
  let d' : Space F →L[ℝ] E := mfderiv I₃ I₁ A' (w,y)
  let c := changeFrame (-(4/w^2)) (F := F)
  have hc (t : Space F) : d' t = d (c t) := change_deriv hA he hw y t
  have h₁ (t : Space F) : d (readJ A J (invChart w,y) t) =
      K (A (invChart w,y)) (d t) := readJ_apply (hA _) J t
  have h₂ (t : Space F) : d' (readJ A' J (w,y) t) = K (A' (w,y)) (d' t) :=
    readJ_apply (hA' _) J t
  have hi : Function.Injective d := ((hA (invChart w,y)).mfderivToContinuousLinearEquiv
    (by decide)).injective
  apply hi
  change d (readJ A J (invChart w,y) (c v)) = d (c (readJ A' J (w,y) v))
  rw [h₁,← hc,← hc,h₂,he w hw]

end AncientKRF.Sphere.Dolbeault
end
