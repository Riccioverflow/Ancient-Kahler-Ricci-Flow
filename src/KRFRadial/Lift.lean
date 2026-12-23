import KRFRadial.Rolle
import DifferentialGeometry.Topology.Manifold.InjectiveLocalDiffeomorph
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
theorem lift {F : E → M} {U : Set E} (hU : IsOpen U)
    (hl : IsLocalDiffeomorphOn I₀ I ∞ F U) (hi : InjOn F U)
    (X : SmoothField I M) {γ : ℝ → M} (hg : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (hX : IsMIntegralCurve γ X) {T : ℝ} (hr : γ T = γ 0)
    (hball : ∀ t ∈ Icc 0 T, γ t ∈ F '' U) :
    ∃ σ : ℝ → E, σ T = σ 0 ∧ ∀ t ∈ Icc 0 T,
      σ t ∈ U ∧ DifferentiableAt ℝ σ t ∧ F (σ t) = γ t ∧
        mfderiv I₀ I F (σ t) (deriv σ t) = X (F (σ t)) := by
  obtain ⟨d,hs,ht,hd⟩ := DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_of_injOn
    hU hl hi
  let σ (r : ℝ) := d.symm (γ r)
  refine ⟨σ,congrArg d.symm hr,fun t h => ?_⟩
  have hm : γ t ∈ d.target := ht.symm ▸ hball t h
  have hz : σ t ∈ U := hs ▸ d.map_target hm
  have md : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ σ t :=
    (d.symm.contMDiffOn.contMDiffAt (d.open_target.mem_nhds hm)).comp t (hg t)
  have ev : (F ∘ σ) =ᶠ[𝓝 t] γ := by
    filter_upwards [(hg t).continuousAt.preimage_mem_nhds (d.open_target.mem_nhds hm)] with r h'
    change F (d.symm (γ r)) = γ r
    rw [← hd]
    exact d.right_inv h'
  have eq : F (σ t) = γ t := ev.eq_of_nhds
  have ds := (contMDiffAt_iff_contDiffAt.mp md).differentiableAt (by simp)
  refine ⟨hz,ds,eq,?_⟩
  have dc := ev.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := I)
  rw [mfderiv_comp t ((hl ⟨_,hz⟩).contMDiffAt.mdifferentiableAt (by simp))
    (md.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,(hX t).mfderiv] at dc
  have d1 := DFunLike.congr_fun dc (1:ℝ)
  have q : (mfderiv I₀ I F (σ t) (deriv σ t) : E) = (X (γ t) : E) :=
    d1.trans (one_smul ℝ (X (γ t)))
  exact q.trans (congrArg (fun y => (X y : E)) eq.symm)

end Radial
end AncientKRF
