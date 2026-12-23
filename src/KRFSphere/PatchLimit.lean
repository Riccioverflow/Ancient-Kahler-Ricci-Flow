import KRFSphere.EquationConvergence

/-! # The smallness assumptions follow from smooth convergence on compact sets -/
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

open DifferentialGeometry.Analysis.Calculus.MapConvergence
variable [FiniteDimensional ℝ F] {S : ℕ → StructureMap F}

theorem eventually_coeff {A : ℕ → ℂ × Jet F → F}
    (h : MapCInfConvergenceOnCompacts (jetTube F) A (fun _ => 0))
    (hs : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (A i) (jetTube F)) :
    ∀ᶠ i in atTop, Coeff (A i) := by
  let : ProperSpace (Jet F) := FiniteDimensional.proper ℝ _
  have hc : IsCompact (box F) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hu : box F ⊆ jetTube F := fun _ hx =>
    ⟨mem_univ _,closedBall_subset_ball (by norm_num : (1:ℝ) < 2) hx.2⟩
  obtain ⟨N,hN⟩ := h _ hc hu 2 small small_pos
  filter_upwards [eventually_ge_atTop N,hs] with i hi hc'
  refine ⟨fun z j hj => hc'.contDiffAt (open_jetTube.mem_nhds ?_),?_,?_,?_⟩
  · exact ⟨mem_univ _,mem_ball_zero_iff.mpr (hj.trans_lt (by norm_num))⟩
  · intro p hp
    simpa only [mapDerivNorm,norm_iteratedFDeriv_zero,sub_zero] using hN i hi 0 (by decide) p hp
  · intro p hp
    simpa only [mapDerivNorm,norm_iteratedFDeriv_one,sub_zero] using hN i hi 1 (by decide) p hp
  · intro p hp
    have h' := hN i hi (1+1) le_rfl p hp
    simp only [mapDerivNorm,sub_zero] at h'
    rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h'
    exact h'

theorem eventually_close (h : MapCInfConvergenceOnCompacts (tube F) S (fun _ => standard)) :
    ∀ᶠ i in atTop, ∀ z y, ‖z‖ ≤ 4 → ‖y‖ ≤ 1 → ‖S i (z,y) - standard‖ ≤ 1/2 := by
  let : ProperSpace F := FiniteDimensional.proper ℝ _
  let C := (closedBall (0:ℂ) 4) ×ˢ closedBall (0:F) 1
  have hc : IsCompact C := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hu : C ⊆ tube F := fun _ hx =>
    ⟨mem_univ _,closedBall_subset_ball (by norm_num : (1:ℝ) < 2) hx.2⟩
  obtain ⟨N,hN⟩ := h _ hc hu 0 (1/2) (by norm_num)
  filter_upwards [eventually_ge_atTop N] with i hi z y hz hy
  simpa only [mapDerivNorm,norm_iteratedFDeriv_zero] using hN i hi 0 le_rfl
    (z,y) ⟨mem_closedBall_zero_iff.mpr hz,mem_closedBall_zero_iff.mpr hy⟩

theorem eventually_patch (h : MapCInfConvergenceOnCompacts (tube F) S (fun _ => standard))
    (hs : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (S i) (tube F))
    (hj : ∀ᶠ i in atTop, ∀ z y, ‖z‖ ≤ 4 → ‖y‖ ≤ 1 → ∀ a, S i (z,y) (S i (z,y) a) = -a) :
    ∀ᶠ i in atTop, Patch (S i) := by
  have he := eventually_coeff (equation_convergence h hs)
    (hs.mono (fun i hi => equation_smooth hi))
  filter_upwards [hj,eventually_close h,he] with i hi hu ha using ⟨hi,hu,ha⟩

end AncientKRF.Sphere.Dolbeault
end
