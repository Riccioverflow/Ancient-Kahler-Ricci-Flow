import KRFSphere.GraphOverlap
import KRFSphere.SmallRhs

/-! # Deforming a compact slice in a product of a sphere and a vector space -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

open Complex
variable {p : ℂ →L[ℝ] F} {K : Operator F} {J : StructureMap F}

variable {J' : StructureMap F}

structure Patch (J : StructureMap F) : Prop where
  square : ∀ z y, ‖z‖ ≤ 4 → ‖y‖ ≤ 1 → ∀ a, J (z,y) (J (z,y) a) = -a
  close : ∀ z y, ‖z‖ ≤ 4 → ‖y‖ ≤ 1 → ‖J (z,y) - standard‖ ≤ 1/2
  coeff : Coeff (equation J)

/-- The graph is an immersion because the first coordinate is the identity.
The imaginary part records which of the two orientations is induced by J. -/
def ComplexGraph (J : StructureMap F) (f : ℂ → F) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 4 →
    (∀ a, residual (J (z,f z)) (fderiv ℝ f z) a = 0) ∧
    0 < (J (z,f z) (1,fderiv ℝ f z 1)).1.im

theorem orientation (hk : ‖K - standard‖ ≤ 1/2) (hp : ‖p‖ ≤ 1) :
    0 < (K (1,p 1)).1.im := by
  have h₁ : ‖p 1‖ ≤ 1 := (p.le_opNorm _).trans (by simpa using hp)
  have h₂ := ((K-standard : Operator F).le_opNorm (1,p 1)).trans
    (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  rw [Prod.norm_def,Prod.norm_def,norm_one,max_eq_left h₁,mul_one] at h₂
  have h₃ := (max_le_iff.mp h₂).1
  change ‖(K (1,p 1)).1-I*1‖ ≤ 1/2 at h₃
  rw [mul_one] at h₃
  have h₄ := (abs_im_le_norm _).trans h₃
  rw [sub_im,I_im,abs_le] at h₄
  linarith

theorem Patch.graph (h : Patch J) (hb : JetBound f 1)
    (he : dbar f = rhs (equation J) f) : ComplexGraph J f := by
  intro z hz
  have hm : ‖f z‖ ≤ 1 := (norm_fst_le (jet f z)).trans (hb.1 z)
  have hp : ‖fderiv ℝ f z‖ ≤ 1 := (norm_snd_le (jet f z)).trans (hb.1 z)
  have hk := h.close z _ hz hm
  exact ⟨invariant (h.square _ _ hz hm) hk hp (anti_zero J f (congrFun he z)),orientation hk hp⟩

variable [CompleteSpace F]

/-- A based invariant graph for a small almost-complex perturbation.
The two closed disks cover the sphere with overlap. The retained smooth
approximations need not be invariant. -/
theorem graph_sphere (hn : Patch J) (hs : Patch J') (ho : Overlap J J') :
    ∃ f g : ℂ → F, ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ Matches (fun _ => 1) f g ∧
      f 0 = 0 ∧ JetBound f 1 ∧ JetBound g 1 ∧ ComplexGraph J f ∧ ComplexGraph J' g ∧
      ∃ X : ℕ → Graph F, TendstoUniformly (fun i => jet (X i).u) (jet f) atTop ∧
        TendstoUniformly (fun i => jet (X i).v) (jet g) atTop := by
  have hc := compatible_of_coeff hn.coeff hs.coeff ho.matches
  obtain ⟨f,g,hf,hg,he,h₀,bf,bg,df,dg,hX⟩ := hc.solution hn.coeff.cont hs.coeff.cont
  exact ⟨f,g,hf,hg,he,h₀,bf,bg,hn.graph bf df,hs.graph bg dg,hX⟩

end AncientKRF.Sphere.Dolbeault
end
