import KRFRadial.Lift
noncomputable section
open Bundle Manifold Set Filter ContinuousAlternatingMap
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Analysis.Calculus

namespace AncientKRF
namespace Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "I₀" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [BoundarylessManifold I M]

theorem no_chart (α : DifferentialForm I M 1)
    (F : E → M) (hF : ContMDiff I₀ I ∞ F)
    {R : ℝ} (hl : IsLocalDiffeomorphOn I₀ I ∞ F (Metric.ball 0 R))
    (hi : InjOn F (Metric.ball 0 R)) (X : SmoothField I M)
    {γ : ℝ → M} (hg : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (hX : IsMIntegralCurve γ X) {T : ℝ} (hT : 0 < T) (hr : γ T = γ 0)
    (hball : ∀ t ∈ Icc 0 T, γ t ∈ F '' Metric.ball 0 R)
    (hv : ∀ z ∈ Metric.ball 0 R, 1/2 ≤ α (F z) (fun _ => X (F z)))
    (hd : ∀ z ∈ Metric.ball 0 R, ∀ v, mfderiv I₀ I F z v = X (F z) →
      ∀ s ∈ Icc (0:ℝ) 1, DifferentialForm.exteriorDerivative α (F (s • z))
        ![mfderiv I₀ I F (s • z) z,mfderiv I₀ I F (s • z) v] ≤ 1/4) : False := by
  obtain ⟨σ,hs,u⟩ := lift Metric.isOpen_ball hl hi X hg hX hr hball
  refine no_return (DifferentialForm.pullback F hF α) hT σ
    (fun t ht => (u t ht).2.1) hs ?_ ?_
  · intro t ht
    rw [value,DifferentialForm.pullback_apply]
    have e := (u t ht).2.2.2
    change 1/2 ≤ α (F (σ t)) (fun _ => mfderiv I₀ I F (σ t) (deriv σ t))
    rw [e]
    exact hv _ (u t ht).1
  · intro t ht s hu
    rw [← DifferentialForm.exteriorDerivative_pullback,DifferentialForm.pullback_apply]
    have e := hd _ (u t ht).1 _ (u t ht).2.2.2 s hu
    refine le_trans (le_of_eq ?_) e
    apply congrArg (DifferentialForm.exteriorDerivative α (F (s • σ t)))
    funext i
    fin_cases i <;> rfl

end Radial
end AncientKRF
