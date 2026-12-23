import KRFSphere.FourPoint
import KRFSphere.Nonlinear

/-! # Quantitative hypotheses on two derivatives in each disk -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

variable {g : ℂ → F} {A B : ℂ × Jet F → F} {r : ℝ}

variable {x y : ℂ}

def box (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] : Set (ℂ × Jet F) :=
  closedBall 0 4 ×ˢ closedBall 0 1

def input (f : ℂ → F) (x : ℂ) : ℂ × Jet F := (x,jet f x)

theorem convex_box : Convex ℝ (box F) :=
  (convex_closedBall _ _).prod (convex_closedBall _ _)

theorem JetBound.mem (h : JetBound f 1) (hx : ‖x‖ ≤ 4) : input f x ∈ box F :=
  ⟨mem_closedBall_zero_iff.mpr hx,mem_closedBall_zero_iff.mpr (h.1 x)⟩

theorem JetBound.osc (h : JetBound f 1) (hx : ‖x‖ ≤ 4) (hy : ‖y‖ ≤ 4) :
    ‖input f y - input f x‖ ≤ 3 * Real.sqrt ‖y-x‖ := by
  have hd : ‖y-x‖ ≤ 8 := by linarith [norm_sub_le y x]
  rw [Prod.norm_def]
  refine max_le ?_ ((h.2 x y).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
  change ‖y-x‖ ≤ _
  have hl : Real.sqrt ‖y-x‖ ≤ 3 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,by linarith⟩
  nlinarith [Real.sq_sqrt (norm_nonneg (y-x)),Real.sqrt_nonneg ‖y-x‖]

theorem jet_distance (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : JetBound (f-g) r) (x : ℂ) : ‖input f x - input g x‖ ≤ r := by
  have hh := h.1 x
  rw [jet_sub hf hg,Pi.sub_apply] at hh
  change ‖((x-x,jet f x - jet g x) : ℂ × Jet F)‖ ≤ r
  rw [sub_self,Prod.norm_def]
  exact max_le (by simpa using (norm_nonneg _).trans hh) hh

theorem jet_difference (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : JetBound (f-g) r) (x y : ℂ) :
    ‖(input f y - input g y) - (input f x - input g x)‖ ≤ r * Real.sqrt ‖y-x‖ := by
  have hh := h.2 x y
  rw [jet_sub hf hg,Pi.sub_apply,Pi.sub_apply] at hh
  rw [Prod.norm_def]
  refine max_le ?_ hh
  change ‖(y-y)-(x-x)‖ ≤ _
  rw [sub_self,sub_self,sub_self,norm_zero]
  exact (norm_nonneg _).trans hh

def small : ℝ := 1/(8*scale)
theorem small_pos : 0 < small := by
  have := scale_pos
  unfold small
  positivity

/-- The expressions are needed for all z only along graphs of norm ≤ 1.
Smallness is tested on a fixed compact set in the finite-dimensional case. -/
structure Coeff (A : ℂ × Jet F → F) : Prop where
  smooth : ∀ z j, ‖j‖ ≤ 1 → ContDiffAt ℝ ∞ A (z,j)
  size : ∀ p ∈ box F, ‖A p‖ ≤ small
  first : ∀ p ∈ box F, ‖fderiv ℝ A p‖ ≤ small
  second : ∀ p ∈ box F, ‖fderiv ℝ (fderiv ℝ A) p‖ ≤ small

theorem Coeff.cont (h : Coeff A) : ContinuousRhs A :=
  fun z j hj => (h.smooth z j hj).continuousAt

theorem Coeff.onBox (h : Coeff A) (p : ℂ × Jet F) (hp : p ∈ box F) :
    ContDiffAt ℝ ∞ A p := h.smooth p.1 p.2 (mem_closedBall_zero_iff.mp hp.2)

theorem Coeff.lip (h : Coeff A) {p q : ℂ × Jet F} (hp : p ∈ box F) (hq : q ∈ box F) :
    ‖A p - A q‖ ≤ small * ‖p-q‖ :=
  convex_box.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (h.onBox x hx).differentiableAt (by decide)) h.first hq hp

theorem Coeff.lip' (h : Coeff A) (p : ℂ × Jet F) (hp : p ∈ box F)
    (q : ℂ × Jet F) (hq : q ∈ box F) :
    ‖fderiv ℝ A p - fderiv ℝ A q‖ ≤ small * ‖p-q‖ :=
  convex_box.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => ((h.onBox x hx).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by decide)) h.second hq hp

end AncientKRF.Sphere.Dolbeault
end
