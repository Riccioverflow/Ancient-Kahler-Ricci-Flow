import KRFRank.ImmersedDisk

/-! # Compact images of two immersed complex charts -/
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

variable {f g : ℂ → M}

omit [IsManifold I₁ ∞ M] in
theorem ComplexAt.reciprocal {z : ℂ} (hz : z ≠ 0)
    (hh : ∀ w, w ≠ 0 → f w = g (invChart w))
    (hg : ComplexAt (D := ℂ) B g (invChart z)) : ComplexAt (D := ℂ) B f z := by
  have he : f =ᶠ[𝓝 z] g ∘ invChart :=
    (eventually_ne_nhds hz).mono fun w hw => hh w hw
  have hi := (invChart_smooth hz).contMDiffAt
  let L (h : ℂ → M) (w : ℂ) : ℂ →L[ℝ] E := mfderiv I₀ I₁ h w
  let J (x : M) : E →ₗ[ℝ] E := B x
  let d : ℂ := -(4/z^2)
  have hd : d ≠ 0 := neg_ne_zero.mpr (div_ne_zero (by norm_num) (pow_ne_zero _ hz))
  have hdv (v : ℂ) : L f z v = L g (invChart z) (d * v) := by
    have hL : L f z = L (g ∘ invChart) z := he.mfderiv_eq
    rw [hL]
    have h := mfderiv_comp_apply z (hg.regular.mdifferentiableAt (by decide))
      (hi.mdifferentiableAt (by decide)) v
    rw [mfderiv_eq_fderiv,(invChart_hasDeriv hz).complexToReal_fderiv.fderiv] at h
    exact h
  refine ⟨(hg.regular.comp z (hi.of_le (by decide))).congr_of_eventuallyEq he,?_,?_⟩
  · change Function.Injective (L f z)
    intro u v h
    have hinj : Function.Injective (L g (invChart z)) := hg.injective
    exact mul_left_cancel₀ hd (hinj ((hdv u).symm.trans (h.trans (hdv v))))
  change ∀ v : ℂ, ∃ w : ℂ, L f z w = J (f z) (L f z v)
  intro v
  obtain ⟨w,hw⟩ : ∃ w : ℂ, L g (invChart z) w = J (g (invChart z)) (L g (invChart z) (d*v)) :=
    hg.invariant (d * v)
  refine ⟨w/d,?_⟩
  rw [hdv,hdv,hh z hz,mul_div_cancel₀ _ hd]
  exact hw

omit [IsManifold I₁ ∞ M] in
theorem disks_extend (hf : ∀ z, ‖z‖ ≤ 4 → ComplexAt (D := ℂ) B f z)
    (hg : ∀ z, ‖z‖ ≤ 4 → ComplexAt (D := ℂ) B g z)
    (hh : ∀ z, z ≠ 0 → f z = g (invChart z)) :
    ∀ z, ComplexAt (D := ℂ) B f z := by
  intro z
  by_cases h : ‖z‖ ≤ 4
  · exact hf z h
  obtain ⟨hn,_,hi,_⟩ := recip_basic (x := z) (by linarith)
  exact ComplexAt.reciprocal hn hh (hg _ (by linarith))

omit [IsManifold I₁ ∞ M] in
theorem disks_compact (hf : ∀ z, ‖z‖ ≤ 4 → ComplexAt (D := ℂ) B f z)
    (hg : ∀ z, ‖z‖ ≤ 4 → ComplexAt (D := ℂ) B g z)
    (hh : ∀ z, z ≠ 0 → f z = g (invChart z)) :
    ∃ K : Set M, K.Nonempty ∧ IsCompact K ∧ Calculus.DiskCovered B K := by
  have he (z : ℂ) (hz : z ≠ 0) : g z = f (invChart z) := by
    rw [hh _ (invChart_ne hz),invChart_invChart hz]
  have ha := disks_extend hf hg hh
  have hb := disks_extend hg hf he
  have h₁ : Continuous f := continuous_iff_continuousAt.mpr fun z => (ha z).regular.continuousAt
  have h₂ : Continuous g := continuous_iff_continuousAt.mpr fun z => (hb z).regular.continuousAt
  refine ⟨range f ∪ range g,⟨f 0,.inl (mem_range_self _)⟩,?_,?_⟩
  · let W := closedBall (0:ℂ) 4
    have hw : IsCompact W := isCompact_closedBall _ _
    have eq : range f ∪ range g = f '' W ∪ g '' W := by
      refine Subset.antisymm ?_ (union_subset_union (image_subset_range _ _) (image_subset_range _ _))
      rintro _ (⟨z,rfl⟩|⟨z,rfl⟩)
      · by_cases h : ‖z‖ ≤ 4
        · exact .inl ⟨z,mem_closedBall_zero_iff.mpr h,rfl⟩
        obtain ⟨hn,_,hi,_⟩ := recip_basic (x := z) (by linarith)
        exact .inr ⟨invChart z,mem_closedBall_zero_iff.mpr (by linarith), (hh _ hn).symm⟩
      by_cases h : ‖z‖ ≤ 4
      · exact .inr ⟨z,mem_closedBall_zero_iff.mpr h,rfl⟩
      obtain ⟨hn,_,hi,_⟩ := recip_basic (x := z) (by linarith)
      exact .inl ⟨invChart z,mem_closedBall_zero_iff.mpr (by linarith), (he _ hn).symm⟩
    rw [eq]
    exact (hw.image h₁).union (hw.image h₂)
  rintro x (⟨z,rfl⟩|⟨z,rfl⟩)
  · exact ⟨f,z,rfl,subset_union_left,ha⟩
  exact ⟨g,z,rfl,subset_union_right,hb⟩

end AncientKRF.Sphere.Dolbeault
end
