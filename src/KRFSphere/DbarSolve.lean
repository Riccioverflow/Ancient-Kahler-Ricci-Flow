import KRFSphere.ChartCut
import KRFSphere.DbarWeight

/-! # Surjectivity for smooth Dolbeault data on the sphere -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {f : ℂ → F}

variable {m : ℂ → ℂ} {g : ℂ → F}

/-- Both equations hold on the entire plane, including both chart origins. -/
theorem sphere_solve (hm : Weight m) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Matches (formWeight m) f g) :
    ∃ u v : ℂ → F, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ Matches m u v ∧
      dbar u = f ∧ dbar v = g := by
  obtain ⟨u,v,hu,hv,h₁,du,dv⟩ := solve_piece hm (f := (cut : ℂ → ℝ) • f)
    (cut.contDiff.smul hf) cut.hasCompactSupport.smul_right
  obtain ⟨b,a,hb,ha,h₂,db,da⟩ := solve_piece hm (f := other • g)
    (other_smooth.smul hg) other_compact.smul_right
  refine ⟨u+a,v+b,hu.add ha,hv.add hb,h₁.add (h₂.flip hm.inverse),?_,?_⟩
  · funext z
    rw [dbar_add (hu.differentiable (by decide) z) (ha.differentiable (by decide) z),
      du,Pi.smul_apply']
    by_cases hz : z = 0
    · subst z
      rw [da,cut.one_of_mem_closedBall (mem_closedBall_self cut.rIn_pos.le),one_smul,add_zero]
    have h' := h.flip (fun _ hz => hm.form_inverse hz)
    rw [(h₂.dbar hm hb) z hz,db,Pi.smul_apply',smul_comm (formWeight m z),
      ← h' z hz,← add_smul,cut_partition hz,one_smul]
  funext z
  rw [dbar_add (hv.differentiable (by decide) z) (hb.differentiable (by decide) z),
    db,Pi.smul_apply']
  by_cases hz : z = 0
  · subst z
    rw [dv,other_zero,one_smul,zero_add]
  have hp := cut_partition (invChart_ne hz)
  rw [invChart_invChart hz] at hp
  rw [(h₁.dbar hm hu) z hz,du,Pi.smul_apply',smul_comm (formWeight m z),
    ← h z hz,← add_smul,hp,one_smul]

end AncientKRF.Sphere.Dolbeault
end
