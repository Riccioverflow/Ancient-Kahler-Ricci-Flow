import FullKRF.TangentJet

/-! # Relative pointwise estimates imply convergence on every bounded moving input -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
open LinearMap CurvatureTrace
namespace Rigidity

set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {l : Filter ℕ}

namespace Jet
variable {g h : ℕ → Jet V} {e : ℕ → ℝ}

theorem metric_bound (he : Tendsto e l (𝓝 0))
    (hm : ∀ i v, |(h i).Q v - (g i).Q v| ≤ e i * (g i).Q v) (v : ℕ → V) :
    Bounded g l v ↔ Bounded h l v := by
  have hsmall := he.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  constructor
  · rintro ⟨C,hc,hC⟩
    refine ⟨2*C,by positivity,?_⟩
    filter_upwards [hsmall,hC] with i hi hv
    have hn : 0 ≤ (g i).Q (v i) := (g i).nn _
    linarith only [hv,(abs_le.mp (hm i (v i))).2,hn,mul_le_mul_of_nonneg_right hi hn]
  · rintro ⟨C,hc,hC⟩
    refine ⟨2*C,by positivity,?_⟩
    filter_upwards [hsmall,hC] with i hi hv
    have hn : 0 ≤ (g i).Q (v i) := (g i).nn _
    linarith only [hv,(abs_le.mp (hm i (v i))).1,mul_le_mul_of_nonneg_right hi hn]

theorem small_error (he : Tendsto e l (𝓝 0))
    {v : ℕ → V} (hv : Bounded g l v) {f : ℕ → ℝ}
    (hf : ∀ i, |f i| ≤ e i * (g i).Q (v i)) : Tendsto f l (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := hv
  have ht := he.abs.mul_const C
  rw [abs_zero,zero_mul] at ht
  have h : ∀ᶠ i in l, |f i| ≤ |e i| * C := by
    filter_upwards [hC] with i hi
    exact (hf i).trans (mul_le_mul (le_abs_self _) hi ((g i).nn _) (abs_nonneg _))
  have hn := ht.neg
  rw [neg_zero] at hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hn ht
    (h.mono fun _ hi => (abs_le.mp hi).1) (h.mono fun _ hi => (abs_le.mp hi).2)

theorem small_three (he : Tendsto e l (𝓝 0))
    {u v w z : ℕ → V} (hu : Bounded g l u) (hv : Bounded g l v) (hw : Bounded g l w)
    (hz : ∀ i, (g i).Q (z i) ≤ e i ^ 2 * (g i).Q (u i) * (g i).Q (v i) * (g i).Q (w i)) :
    Null g l z := by
  obtain ⟨A,_,ha⟩ := hu
  obtain ⟨B,_,hb⟩ := hv
  obtain ⟨C,_,hc⟩ := hw
  have ht := (((he.pow 2).mul_const A).mul_const B).mul_const C
  norm_num at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun i => (g i).nn _) ?_
  filter_upwards [ha,hb,hc] with i hi hj hk
  apply (hz i).trans
  have h₁ : 0 ≤ (g i).Q (v i) := (g i).nn _
  have h₂ : 0 ≤ (g i).Q (w i) := (g i).nn _
  have h₃ : 0 ≤ A := ((g i).nn _).trans hi
  have h₄ : 0 ≤ B := h₁.trans hj
  gcongr


end Jet
end Rigidity

end Paper
end AncientKRF
end
