import KRFSphere.DbarTwist
import Mathlib.Analysis.Complex.Liouville

/-! # The normal equation with one fixed value has a unique solution -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

variable {u v a b : ℂ → F}

theorem bounded_normal (h : Matches (fun _ => 1) u v) (hu : Continuous u) (hv : Continuous v) :
    Bornology.IsBounded (Set.range u) := by
  let K := closedBall (0:ℂ) 2
  have hk : IsCompact K := isCompact_closedBall _ _
  apply ((hk.image hu).union (hk.image hv)).isBounded.subset
  rintro _ ⟨z,rfl⟩
  by_cases hz : ‖z‖ ≤ 2
  · exact Or.inl ⟨z,mem_closedBall_zero_iff.mpr hz,rfl⟩
  have hn : 0 < ‖z‖ := by linarith
  refine Or.inr ⟨invChart z,?_,?_⟩
  · unfold K
    rw [mem_closedBall_zero_iff,invChart,norm_div,div_le_iff₀ hn]
    norm_num
    linarith
  rw [h _ (invChart_ne (norm_pos_iff.mp hn)),invChart_invChart (norm_pos_iff.mp hn),one_smul]

theorem normal_constant (h : Matches (fun _ => 1) u v)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hd : dbar u = 0) (z w : ℂ) :
    u z = u w := by
  have hf : Differentiable ℂ u := fun x =>
    (complex_iff (hu.differentiable (by decide) x)).mpr (congrFun hd x)
  exact hf.apply_eq_apply_of_bounded (bounded_normal h hu.continuous hv.continuous) z w

theorem normal_unique (h : Matches (fun _ => 1) u v)
    (h' : Matches (fun _ => 1) a b)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hd : dbar u = dbar a) {p : ℂ} (hp : u p = a p) :
    u = a ∧ v = b := by
  have hm : Matches (fun _ => 1) (u-a) (v-b) := by
    intro z hz
    rw [Pi.sub_apply,h _ hz,h' _ hz,Pi.sub_apply,smul_sub]
  have hz : dbar (u-a) = 0 := by
    funext z
    have h₁ := hu.differentiable (by decide) z
    have h₂ := ha.differentiable (by decide) z
    change dbar (u-a) z = 0
    have he := congrFun hd z
    simp only [dbar] at he
    rw [dbar,fderiv_sub h₁ h₂,sub_apply,sub_apply,smul_sub,
      sub_add_sub_comm,smul_sub,he,sub_self]
  have hu' : u = a := by
    funext z
    have he := normal_constant hm (hu.sub ha) (hv.sub hb) hz z p
    rwa [Pi.sub_apply,Pi.sub_apply,hp,sub_self,sub_eq_zero] at he
  refine ⟨hu',?_⟩
  have he : EqOn v b ({0}ᶜ : Set ℂ) := by
    intro z hz
    rw [h _ hz,h' _ hz,hu']
  exact funext fun z => he.closure hv.continuous hb.continuous (dense_compl_singleton (0:ℂ) z)

end AncientKRF.Sphere.Dolbeault
end
