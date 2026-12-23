import KRFPropagation.Upper
import DifferentialGeometry.Analysis.Calculus.DiniComparison

/-! # Integrate the distance inequality using only an interior Dini estimate -/
noncomputable section
open Set Filter DifferentialGeometry.Analysis.Calculus
open scoped Topology
namespace AncientKRF.Reduced

/-- No differential inequality at the terminal time is required. -/
theorem endpoint_le {u v : ℝ} {f : ℝ → ℝ} (huv : u < v)
    (hc : ContinuousOn f (Icc u v))
    (hd : ∀ s ∈ Ioo u v, UpperRightDiniLE f s 0) :
    f v ≤ f u := by
  have hright : Tendsto f (𝓝[>] u) (𝓝 (f u)) :=
    (hc _ ⟨le_rfl,huv.le⟩).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ⟨le_rfl,huv⟩))
  apply ge_of_tendsto hright
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds huv)]
    with t hut htv
  have ht : u < t := hut
  have hv : t < v := htv
  have hm := antitoneOn_of_upperRightDiniLE
    (hc.mono (Icc_subset_Icc ht.le le_rfl))
    (fun s hs => hd s ⟨ht.trans_le hs.1,hs.2⟩)
  exact hm ⟨le_rfl,hv.le⟩ ⟨hv.le,le_rfl⟩ hv.le

theorem integrate_inverse_root {u v c : ℝ} {d : ℝ → ℝ} (hu : 0 < u) (huv : u < v)
    (hc : ContinuousOn d (Icc u v))
    (hd : ∀ s ∈ Ioo u v, UpperRightDiniLE d s (c / Real.sqrt s)) :
    d v ≤ d u + (2*c)*(Real.sqrt v - Real.sqrt u) := by
  let e : ℝ → ℝ := fun s => (-(2*c))*Real.sqrt s
  have he : Continuous e := by unfold e; fun_prop
  have has : ∀ s ∈ Ioo u v, UpperRightDiniLE (fun t => d t + e t) s 0 := by
    intro s hs
    have hs' := hu.trans hs.1
    have h1 : HasDerivAt e ((-(2*c))*(1/(2*Real.sqrt s))) s :=
      ((hasDerivAt_id' s).sqrt hs'.ne').const_mul (-(2*c))
    have h2 := upperRightDiniLE_add (hd s hs) (upperRightDiniLE_of_hasDerivAt h1)
    rw [show c/Real.sqrt s + (-(2*c))*(1/(2*Real.sqrt s)) = 0 by ring] at h2
    exact h2
  have hb := endpoint_le huv (hc.add he.continuousOn) has
  change d v + (-(2*c))*Real.sqrt v ≤ d u + (-(2*c))*Real.sqrt u at hb
  linarith only [hb]

end AncientKRF.Reduced
