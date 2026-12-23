import KRFSphere.DbarBound
import KRFSphere.DbarNormal

/-! # Uniform estimate for a normalized solution on the sphere -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {f : ℂ → F}

variable {A : ℝ} {g : ℂ → F}

theorem cut_le (z : ℂ) : ‖cut z‖ ≤ 1 := by
  rw [Real.norm_of_nonneg cut.nonneg]
  exact cut.le_one

theorem other_le (z : ℂ) : ‖other z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz,other_zero]
  rw [other,ite_eq_right hz,Real.norm_of_nonneg (sub_nonneg.mpr cut.le_one)]
  exact sub_le_self _ cut.nonneg

theorem other_support : Function.support other ⊆ closedBall (0:ℂ) 4 := by
  intro w hw
  by_contra hn
  rw [mem_closedBall_zero_iff,not_le] at hn
  have hh : 0 < ‖w‖ := by linarith
  have he : invChart w ∈ closedBall (0:ℂ) cut.rIn := by
    rw [mem_closedBall_zero_iff,invChart,norm_div,div_le_iff₀ hh]
    simpa [cut] using hn.le
  exact hw (by rw [other,ite_eq_right (norm_pos_iff.mp hh),cut.one_of_mem_closedBall he,sub_self])

omit [CompleteSpace F] in
theorem cutoff_bound {χ : ℂ → ℝ} (hχ : Function.support χ ⊆ closedBall (0:ℂ) 4)
    (hh : ∀ z, ‖χ z‖ ≤ 1) (ha : 0 ≤ A) (hf : ∀ z, ‖z‖ ≤ 4 → ‖f z‖ ≤ A) :
    Function.support (χ • f) ⊆ closedBall (0:ℂ) 4 ∧ ∀ z, ‖(χ • f) z‖ ≤ A := by
  have hs : Function.support (χ • f) ⊆ closedBall (0:ℂ) 4 := by
    intro z hz
    exact hχ (show χ z ≠ 0 from fun he => hz (by rw [Pi.smul_apply',he,zero_smul]))
  refine ⟨hs,fun z => ?_⟩
  by_cases h : (χ • f) z = 0
  · rwa [h,norm_zero]
  have ht := hf z (mem_closedBall_zero_iff.mp (hs h))
  rw [Pi.smul_apply',norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hh z)).trans ht

theorem bounded_pair (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Matches (formWeight (fun _ => 1)) f g) (ha : 0 ≤ A)
    (hf' : ∀ z, ‖z‖ ≤ 4 → ‖f z‖ ≤ A) (hg' : ∀ z, ‖z‖ ≤ 4 → ‖g z‖ ≤ A) :
    ∃ u v : ℂ → F, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ Matches (fun _ => 1) u v ∧
      dbar u = f ∧ (∀ z, ‖u z‖ ≤ 32*A) ∧ (∀ z, ‖v z‖ ≤ 32*A) := by
  have hc : Function.support cut ⊆ closedBall (0:ℂ) 4 := by
    rw [cut.support_eq]
    exact ball_subset_closedBall
  obtain ⟨hs,h₀⟩ := cutoff_bound hc cut_le ha hf'
  obtain ⟨ht,h₁⟩ := cutoff_bound other_support other_le ha hg'
  obtain ⟨u,v,hu,hv,he,du,_,bu,bv⟩ :=
    normal_piece (cut.contDiff.smul hf) hs ha h₀
  obtain ⟨b,a,hb,ha',he',db,da,bb,ba⟩ :=
    normal_piece (other_smooth.smul hg) ht ha h₁
  refine ⟨u+a,v+b,hu.add ha',hv.add hb,he.add (he'.flip normal_weight.inverse),?_,?_,?_⟩
  · funext z
    rw [dbar_add (hu.differentiable (by decide) z) (ha'.differentiable (by decide) z),
      du,Pi.smul_apply']
    by_cases hz : z = 0
    · subst z
      rw [da,cut.one_of_mem_closedBall (mem_closedBall_self cut.rIn_pos.le),one_smul,add_zero]
    have h' := h.flip (fun _ hz => normal_weight.form_inverse hz)
    rw [(he'.dbar normal_weight hb) z hz,db,Pi.smul_apply',smul_comm (formWeight _ z),
      ← h' z hz,← add_smul,cut_partition hz,one_smul]
  · intro z
    exact (norm_add_le _ _).trans (by linarith [bu z,ba z])
  · intro z
    exact (norm_add_le _ _).trans (by linarith [bv z,bb z])

end AncientKRF.Sphere.Dolbeault
end
