import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.Basic

/-! # Compactly supported local data for the weak maximum principle -/
noncomputable section
open Metric Filter Set
open scoped ContDiff Topology
namespace AncientKRF.Sphere.Calculus
set_option maxHeartbeats 640000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℂ → E} {r : ℂ → ℝ} {p : ℂ}

theorem compact_germ (hf : ContDiffAt ℝ 1 f p) :
    ∃ g : ℂ → E, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ g =ᶠ[𝓝 p] f := by
  obtain ⟨R,hR,h⟩ := nhds_basis_closedBall.mem_iff.mp (hf.eventually (by decide))
  let b : ContDiffBump p := ⟨R/2,R,by positivity,by linarith⟩
  refine ⟨fun z => b z • f z, contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro z
    by_cases hz : z ∈ closedBall p R
    · exact b.contDiffAt.smul (h hz)
    · apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
      have hl : b.rOut ≤ dist y p := le_of_not_ge (mt mem_closedBall.mpr hy)
      rw [b.zero_of_le_dist hl,zero_smul]
  · exact b.hasCompactSupport.smul_right
  · filter_upwards [b.eventuallyEq_one] with z hz
    rw [show b z = 1 from hz,one_smul]

end AncientKRF.Sphere.Calculus
end
