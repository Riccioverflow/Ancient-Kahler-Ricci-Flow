import KRFSphere.Center
import KRFSphere.MapArea

/-! # Complex tangent planes of the deformed graph -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative)

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {q : SmoothRiemannianMetric 𝓘(ℝ,E) M} {B : TangentJ 𝓘(ℝ,E) M}

local notation "I₀" => 𝓘(ℝ,ℂ)
local notation "I₁" => 𝓘(ℝ,E)


open Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {S : StructureMap F} {Φ : Space F → M}
local notation "I₃" => 𝓘(ℝ,Space F)
local notation "I₄" => 𝓘(ℝ,ℂ × Jet F)


variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace D Y]
local notation "I₂" => 𝓘(ℝ,D)

/-- The image of the differential is a complex subspace. No assertion
about the parametrization being complex linear is made here. -/
structure ComplexAt (B : TangentJ I₁ M) (u : Y → M) (y : Y) : Prop where
  regular : ContMDiffAt I₂ I₁ 1 u y
  injective : Function.Injective (mfderiv I₂ I₁ u y)
  invariant : ∀ v, ∃ w, mfderiv I₂ I₁ u y w = B (u y) (mfderiv I₂ I₁ u y v)

omit [IsManifold I₁ ∞ M] in
theorem TubeMap.complexAt (h : TubeMap B S Φ) {f : ℂ → F}
    (hf : ContDiff ℝ 1 f) (hb : JetBound f 1) (hc : ComplexGraph S f)
    (z : ℂ) (hz : ‖z‖ ≤ 4) :
    ComplexAt (D := ℂ) B (fun w => Φ (w,f w)) z := by
  let j := fun w => (w,f w)
  have hj : ContDiff ℝ 1 j := contDiff_id.prodMk hf
  have ht : j z ∈ tube F := ⟨mem_univ _,mem_ball_zero_iff.mpr
    (((norm_fst_le (jet f z)).trans (hb.1 z)).trans_lt (by norm_num))⟩
  have hd : ContMDiffAt I₃ I₁ 1 Φ (j z) :=
    (h.smooth.contMDiffAt (open_tube.mem_nhds ht)).of_le (by decide)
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
    exact congrArg Prod.fst (h.inj _ ht heq)
  intro v
  let L := liftGraph (fderiv ℝ f z)
  let w := (S (j z) (L v)).1
  have heq : S (j z) (L v) = L w := by
    apply Prod.ext
    · rfl
    exact sub_eq_zero.mp ((hc z hz).1 v)
  refine ⟨w,?_⟩
  rw [he,he]
  exact (congrArg (mfderiv I₃ I₁ Φ (j z)) heq.symm).trans (h.intertwines _ ht _)

omit [IsManifold I₁ ∞ M] in
theorem ComplexAt.of_chart {u : Y → M} {a : ℂ → Y} {z : ℂ}
    (ha : IsLocalDiffeomorphAt I₀ I₂ ∞ a z) (h : ComplexAt (D := ℂ) B (u ∘ a) z) :
    ComplexAt (D := D) B u (a z) := by
  have hu : ContMDiffAt I₂ I₁ 1 u (a z) := by
    have hg : ContMDiffAt I₀ I₁ 1 (u ∘ a) (ha.localInverse (a z)) := by
      rw [ha.localInverse_left_inv ha.localInverse_mem_target]
      exact h.regular
    apply (hg.comp (a z) (ha.contMDiffAt_localInverse.of_le (by decide))).congr_of_eventuallyEq
    filter_upwards [ha.localInverse_open_source.mem_nhds ha.localInverse_mem_source] with y hy
    exact congrArg u (ha.localInverse_right_inv hy).symm
  have hd (v : ℂ) := mfderiv_comp_apply z (hu.mdifferentiableAt (by decide))
    (ha.contMDiffAt.mdifferentiableAt (by decide)) v
  have hs : Function.Surjective (mfderiv I₀ I₂ a z) :=
    (ha.mfderivToContinuousLinearEquiv (by decide)).surjective
  refine ⟨hu,?_,?_⟩
  · intro v w h₁
    obtain ⟨r,rfl⟩ := hs v
    obtain ⟨s,rfl⟩ := hs w
    exact congrArg (mfderiv I₀ I₂ a z) (h.injective ((hd r).trans (h₁.trans (hd s).symm)))
  intro v
  obtain ⟨r,rfl⟩ := hs v
  obtain ⟨w,hw⟩ := h.invariant r
  refine ⟨mfderiv I₀ I₂ a z w,?_⟩
  rw [hd,hd] at hw
  exact hw

end AncientKRF.Sphere.Dolbeault
end
