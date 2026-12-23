import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-! # Uniform variation of quadratic forms on a finite coefficient sphere -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF.Soliton
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι]

def frameQuad (c : ι → ℝ) : (ι → ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B => ∑ i, ∑ j, c i * c j * B i j
      map_add' := by
        intro B D
        simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro r B
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring }

theorem frameQuad_apply (c : ι → ℝ) (B : ι → ι → ℝ) :
    frameQuad c B = ∑ i, ∑ j, c i * c j * B i j := rfl

theorem frameQuad_continuous :
    Continuous (fun z : (ι → ι → ℝ) × (ι → ℝ) => frameQuad z.2 z.1) := by
  simp_rw [frameQuad_apply]
  refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => ?_))
  fun_prop

theorem uniform_quadratic_rise (B : ℝ → ι → ι → ℝ) (hB : DifferentiableAt ℝ B 0)
    (hp : ∀ c : ι → ℝ, ‖c‖ = 1 → 0 < deriv (fun t => frameQuad c (B t)) 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ c : ι → ℝ, ‖c‖ = 1 → frameQuad c (B 0) < frameQuad c (B t) := by
  have hk : IsCompact (Metric.sphere (0 : ι → ℝ) 1) := isCompact_sphere _ _
  have hu : ∀ᶠ t in 𝓝 (0:ℝ), ∀ c ∈ Metric.sphere (0 : ι → ℝ) 1,
      0 < frameQuad c (dslope B 0 t) := by
    apply hk.eventually_forall_of_forall_eventually (P := fun t c => 0 < frameQuad c (dslope B 0 t))
    intro c hc
    have ht : ContinuousAt (fun z : ℝ × (ι → ℝ) => (dslope B 0 z.1,z.2)) (0,c) :=
      (ContinuousAt.comp (x := ((0:ℝ),c)) (f := Prod.fst)
        (g := dslope B 0) (continuousAt_dslope_same.mpr hB) continuousAt_fst).prodMk continuousAt_snd
    have h₀ : 0 < frameQuad c (dslope B 0 0) := by
      rw [← (frameQuad c).dslope_comp B 0 0 (fun _ => hB),dslope_same]
      exact hp c (by simpa using hc)
    exact (frameQuad_continuous.continuousAt.comp ht).eventually (lt_mem_nhds h₀)
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t h ht
  intro c hc
  apply sub_pos.mp
  rw [← map_sub,← sub_smul_dslope,map_smul,smul_eq_mul,sub_zero]
  exact mul_pos ht (h c (by simpa using hc))

theorem coefficient_margin {P : (ι → ℝ) → ℝ} (hc : Continuous P)
    (hp : ∀ c, ‖c‖ = 1 → 0 < P c) : ∃ δ > (0:ℝ), ∀ c, ‖c‖ = 1 → δ ≤ P c := by
  have hk : IsCompact (Metric.sphere (0 : ι → ℝ) 1) := isCompact_sphere _ _
  by_cases he : (Metric.sphere (0 : ι → ℝ) 1).Nonempty
  · obtain ⟨c,hc',hm⟩ := hk.exists_isMinOn he hc.continuousOn
    exact ⟨P c,hp c (by simpa using hc'),fun d hd => hm (by simpa using hd)⟩
  exact ⟨1,one_pos,fun c h => (he ⟨c,by simpa using h⟩).elim⟩

end AncientKRF.Soliton
end
