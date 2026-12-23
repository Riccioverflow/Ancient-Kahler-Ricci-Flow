import KRFRank.SurfaceInverse
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # A leaf atlas with ambient chart extensions gives local retractions -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff

namespace AncientKRF.Rectangles
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type*} [TopologicalSpace N] {i : N → M}
local notation "I₁" => 𝓘(ℝ,E)
variable {k : ℕ}
local notation "Vk" => EuclideanSpace ℝ (Fin k)



namespace LeafChart
variable (a : ∀ p, LeafChart k E i p)

theorem retract (x : N) :
    letI := atlasOf a
    ∃ R : M → N, ContMDiffAt I₁ 𝓘(ℝ,Vk) ∞ R (i x) ∧ R ∘ i =ᶠ[𝓝 x] id := by
  let := atlasOf a
  let : IsManifold 𝓘(ℝ,Vk) ∞ N := manifold a
  let c := a x
  have hu : c.extend (i x) ∈ c.chart.target := by
    rw [← show c.chart x = c.extend (i x) from congrFun c.eq x]
    exact c.chart.map_source c.mem
  have hv : ContMDiffOn 𝓘(ℝ,Vk) 𝓘(ℝ,Vk) ∞ c.chart.symm c.chart.target :=
    contMDiffOn_chart_symm (x := x)
  refine ⟨c.chart.symm ∘ c.extend,
    (hv.contMDiffAt (c.chart.open_target.mem_nhds hu)).comp _ (c.forward x c.mem),?_⟩
  rw [Function.comp_assoc,← c.eq]
  filter_upwards [c.chart.open_source.mem_nhds c.mem] with y hy using c.chart.left_inv hy

theorem injective (x : N) :
    letI := atlasOf a
    Function.Injective (mfderiv 𝓘(ℝ,Vk) I₁ i x) := by
  let := atlasOf a
  obtain ⟨R,hR,h⟩ := retract a x
  have hd := h.mfderiv_eq (I := 𝓘(ℝ,Vk)) (I' := 𝓘(ℝ,Vk))
  rw [mfderiv_comp x (hR.mdifferentiableAt (by decide))
    ((inclusion a).mdifferentiable (by decide) x),mfderiv_id] at hd
  have he (v : TangentSpace 𝓘(ℝ,Vk) x) :
      mfderiv I₁ 𝓘(ℝ,Vk) R (i x) (mfderiv 𝓘(ℝ,Vk) I₁ i x v) = v :=
    congrArg (fun L => L v) hd
  intro v w hv
  exact (he v).symm.trans ((congrArg (mfderiv I₁ 𝓘(ℝ,Vk) R (i x)) hv).trans (he w))

end LeafChart
end AncientKRF.Rectangles
end
