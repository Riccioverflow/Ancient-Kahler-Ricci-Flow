import KRFSphere.CompactGerm

/-! # Compactly supported local data for the weak maximum principle -/
noncomputable section
open Metric Filter Set
open scoped ContDiff Topology
namespace AncientKRF.Sphere.Calculus
set_option maxHeartbeats 640000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℂ → E} {r : ℂ → ℝ} {p : ℂ}


/-- Near a strict maximum, localize a field by a smooth nondecreasing
function of the value. Outside the small disk the field vanishes on a
neighborhood, including at its boundary. -/
theorem localize (hr : ContDiffAt ℝ 1 r p)
    (hm : ∀ᶠ z in 𝓝 p, z ≠ p → r z < r p)
    {S : Set ℂ} (hS : S ∈ 𝓝 p) (A : ℂ → E) :
    ∃ (c : ℝ) (B : ℂ → E), c < r p ∧ HasCompactSupport B ∧
      B =ᶠ[𝓝 p] (fun z => expNegInvGlue (r z - c) • A z) ∧
      ∀ z : ℂ, B =ᶠ[𝓝 z] 0 ∨
        z ∈ S ∧ B =ᶠ[𝓝 z] (fun y => expNegInvGlue (r y - c) • A y) := by
  obtain ⟨R,hR,h⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hm.and (hr.eventually (by decide))).and (eventually_mem_set.mpr hS))
  have hc : ContinuousOn r (sphere p R) := fun z hz =>
    (h (sphere_subset_closedBall hz)).1.2.continuousAt.continuousWithinAt
  obtain ⟨z,hz,hz'⟩ := (isCompact_sphere p R).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hR.le) hc
  have hzp : z ≠ p := by
    intro he
    exact hR.ne (by simpa [he,mem_sphere] using hz)
  obtain ⟨c,hc₁,hc₂⟩ := exists_between ((h (sphere_subset_closedBall hz)).1.1 hzp)
  let G := fun y => expNegInvGlue (r y - c) • A y
  let B := (ball p R).indicator G
  have hb (y : ℂ) (hy : y ∈ ball p R) : B =ᶠ[𝓝 y] G :=
    by
      filter_upwards [isOpen_ball.mem_nhds hy] with w hw
      exact indicator_of_mem hw _
  refine ⟨c,B,hc₂,?_,hb _ (mem_ball_self hR),?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p R)
    intro z hz
    by_contra hu
    exact hz (indicator_of_notMem (fun h => hu (ball_subset_closedBall h)) _)
  intro y
  by_cases hy : y ∈ ball p R
  · exact Or.inr ⟨(h (ball_subset_closedBall hy)).2,hb y hy⟩
  left
  by_cases hy' : y ∈ closedBall p R
  · have hys : y ∈ sphere p R := mem_sphere.mpr
      (le_antisymm (mem_closedBall.mp hy') (not_lt.mp (mt mem_ball.mpr hy)))
    have hlt : r y < c := lt_of_le_of_lt (hz' hys) hc₁
    filter_upwards [(h hy').1.2.continuousAt.eventually (gt_mem_nhds hlt)] with w hw
    by_cases hw' : w ∈ ball p R
    · rw [show B w = G w from indicator_of_mem hw' _]
      unfold G
      rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (le_of_lt hw)),zero_smul]
      rfl
    exact indicator_of_notMem hw' _
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy'] with w hw
  exact indicator_of_notMem (fun h => hw (ball_subset_closedBall h)) _

end AncientKRF.Sphere.Calculus
end
