import DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Bilinear

/-! # Higher derivatives from a linear first-order system -/
noncomputable section
open Filter Set
open scoped ContDiff Topology
open DifferentialGeometry.Analysis.Calculus.MapConvergence
namespace AncientKRF.LocalEquation
set_option maxHeartbeats 850000

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {U K : Set E} {f : ℕ → E → W} {g : E → W}

theorem c_zero (hu : TendstoUniformlyOn f g atTop K) :
    MapCPConvergenceOn K 0 f g := by
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu ε hε)
  refine ⟨N,fun n hn r hr x hx => ?_⟩
  obtain rfl := Nat.eq_zero_of_le_zero hr
  rw [mapDerivNorm,norm_iteratedFDeriv_zero,← dist_eq_norm,dist_comm]
  exact (hN n hn x hx).le

theorem jets (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {A : ℕ → E → W →L[ℝ] E →L[ℝ] W} {B : E → W →L[ℝ] E →L[ℝ] W}
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U) (hB : ContDiffOn ℝ ∞ B U)
    (hc : MapCInfConvergenceOnCompacts U A B)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) (hg : ContDiffOn ℝ ∞ g U)
    (hd : ∀ i, ∀ x ∈ U, HasFDerivAt (f i) (A i x (f i x)) x)
    (he : ∀ x ∈ U, HasFDerivAt g (B x (g x)) x)
    (hu : TendstoUniformlyOn f g atTop K) :
    ∀ m, MapCPConvergenceOn K m f g := by
  have h0 := c_zero hu
  intro m
  induction m with
  | zero => exact h0
  | succ m ih =>
    have hm : (m : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    apply MapCPConvergenceOn.succ_of_fderiv hU hKU h0 _
      (fun i => (hf i).differentiableOn (by simp)) (hg.differentiableOn (by simp))
    let ev := ContinuousLinearMap.id ℝ (W →L[ℝ] E →L[ℝ] W)
    have hb := MapCPConvergenceOn.bilinear ev hK (hc K hK hKU m) ih
      (fun x hx => (hB.contDiffAt (hU.mem_nhds (hKU hx))).of_le hm)
      (fun x hx => (hg.contDiffAt (hU.mem_nhds (hKU hx))).of_le hm)
      (Eventually.of_forall fun i x hx => ((hA i).contDiffAt (hU.mem_nhds (hKU hx))).of_le hm)
      (Eventually.of_forall fun i x hx => ((hf i).contDiffAt (hU.mem_nhds (hKU hx))).of_le hm)
    exact hb.congr hU hKU (fun i x hx => (hd i x hx).fderiv)
      (fun x hx => (he x hx).fderiv)

end AncientKRF.LocalEquation
end
