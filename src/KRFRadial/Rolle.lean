import KRFRadial.Skew
noncomputable section
open Bundle Manifold Set Filter ContinuousAlternatingMap
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Analysis.Calculus

namespace AncientKRF
namespace Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "I₀" => 𝓘(ℝ,E)
theorem no_return (α : DifferentialForm I₀ E 1) {T : ℝ} (hT : 0 < T)
    (σ : ℝ → E) (hs : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ σ t) (hr : σ T = σ 0)
    (hv : ∀ t ∈ Icc 0 T, 1/2 ≤ linear α (σ t) (deriv σ t))
    (hd : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc (0:ℝ) 1,
      exteriorDerivative α (s • σ t) ![σ t,deriv σ t] ≤ 1/4) : False := by
  let P := radialPotential (linear α) 0
  have test (t : ℝ) (ht : t ∈ Icc 0 T) :
      DifferentiableAt ℝ P (σ t) ∧
      linear α (σ t) (deriv σ t) - 1/4 ≤ fderiv ℝ P (σ t) (deriv σ t) := by
    apply potential_lower isOpen_univ ((regular α).of_le (by simp)).contDiffOn
      (fun _ _ => mem_univ _) _ _ (by norm_num)
    intro s hs'
    rw [sub_zero,zero_add,skew]
    exact hd t ht s hs'
  have inc : StrictMonoOn (P ∘ σ) (Icc 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => ((test t ht).1.continuousAt.comp (hs t ht).continuousAt).continuousWithinAt
    intro t hi
    have ht := interior_subset hi
    have d := (test t ht).1.hasFDerivAt.comp_hasDerivAt t (hs t ht).hasDerivAt
    rw [d.deriv]
    linarith only [hv t ht,(test t ht).2]
  have h := inc (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT
  exact (ne_of_lt h) (congrArg P hr.symm)

end Radial
end AncientKRF
