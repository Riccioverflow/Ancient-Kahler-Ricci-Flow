import KRFRank.ImmersedPair

/-! # Projecting a deformed sphere from charts with redundant parameters -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative)

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {q : SmoothRiemannianMetric 𝓘(ℝ,E) M} {B : TangentJ 𝓘(ℝ,E) M}

local notation "I₀" => 𝓘(ℝ,ℂ)
local notation "I₁" => 𝓘(ℝ,E)


open Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {S : StructureMap F} {Φ : Space F → M}
local notation "I₃" => 𝓘(ℝ,Space F)
local notation "I₄" => 𝓘(ℝ,ℂ × Jet F)

/-- A chart with extra parameters. Only planes of slope at most one
must project immersively. The ambient derivative may have a kernel. -/
structure Projects (B : TangentJ I₁ M) (S : StructureMap F) (Φ : Space F → M) : Prop where
  smooth : ∀ z y, ‖z‖ ≤ 4 → ‖y‖ ≤ 1 → ContMDiffAt I₃ I₁ 1 Φ (z,y)
  inj : ∀ z y, ‖z‖ ≤ 4 → ‖y‖ ≤ 1 → ∀ p : ℂ →L[ℝ] F, ‖p‖ ≤ 1 →
    Function.Injective (fun a : ℂ => mfderiv I₃ I₁ Φ (z,y) (liftGraph p a))
  intertwines : ∀ z y, ‖z‖ ≤ 4 → ‖y‖ ≤ 1 → ∀ v,
    mfderiv I₃ I₁ Φ (z,y) (S (z,y) v) = B (Φ (z,y)) (mfderiv I₃ I₁ Φ (z,y) v)

omit [IsManifold I₁ ∞ M] in
theorem Projects.complexAt (h : Projects B S Φ) {f : ℂ → F}
    (hf : ContDiff ℝ 1 f) (hb : JetBound f 1) (hc : ComplexGraph S f)
    (z : ℂ) (hz : ‖z‖ ≤ 4) :
    ComplexAt (D := ℂ) B (fun w => Φ (w,f w)) z := by
  let j := fun w => (w,f w)
  have hj : ContDiff ℝ 1 j := contDiff_id.prodMk hf
  have ht : ‖f z‖ ≤ 1 := (norm_fst_le (jet f z)).trans (hb.1 z)
  have hd : ContMDiffAt I₃ I₁ 1 Φ (j z) := h.smooth z _ hz ht
  have hm : HasFDerivAt j (liftGraph (fderiv ℝ f z)) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hf.differentiable (by decide) z).hasFDerivAt
  have he (v : ℂ) : mfderiv I₀ I₁ (Φ ∘ j) z v =
      mfderiv I₃ I₁ Φ (j z) (liftGraph (fderiv ℝ f z) v) := by
    rw [mfderiv_comp_apply z (hd.mdifferentiableAt (by decide))
      hm.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,hm.fderiv]
    rfl
  change ComplexAt (D := ℂ) B (Φ ∘ j) z
  refine ⟨hd.comp z hj.contMDiff.contMDiffAt,?_,?_⟩
  · intro v w heq
    rw [he,he] at heq
    exact h.inj z _ hz ht _ ((norm_snd_le (jet f z)).trans (hb.1 z)) heq
  intro v
  let L := liftGraph (fderiv ℝ f z)
  let w := (S (j z) (L v)).1
  have heq : S (j z) (L v) = L w := by
    apply Prod.ext
    · rfl
    exact sub_eq_zero.mp ((hc z hz).1 v)
  refine ⟨w,?_⟩
  rw [he,he]
  exact (congrArg (mfderiv I₃ I₁ Φ (j z)) heq.symm).trans (h.intertwines z _ hz ht _)

omit [IsManifold I₁ ∞ M] in
theorem compact_image [CompleteSpace F] {S' : StructureMap F} {Ψ : Space F → M}
    (h₁ : Patch S) (h₂ : Patch S') (ho : Overlap S S')
    (hf : Projects B S Φ) (hg : Projects B S' Ψ)
    (he : ∀ z, z ≠ 0 → ∀ y : F, ‖y‖ ≤ 1 → Ψ (z,y) = Φ (invChart z,y)) :
    ∃ K : Set M, K.Nonempty ∧ IsCompact K ∧ Calculus.DiskCovered B K := by
  obtain ⟨f,g,af,ag,hm,_,bf,bg,cf,cg,_⟩ := graph_sphere h₁ h₂ ho
  apply disks_compact (hg.complexAt ag bg cg) (hf.complexAt af bf cf)
  intro z hz
  rw [he z hz (g z) ((norm_fst_le (jet g z)).trans (bg.1 z)),hm z hz,one_smul]

end AncientKRF.Sphere.Dolbeault
end
