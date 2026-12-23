import KRFRank.GlobalMinimum
import Mathlib.Analysis.Normed.Module.Basic

/-! # Local descent by one of two segments whose ends are connected below the level -/
noncomputable section
open Set Filter
open scoped Topology

namespace AncientKRF.Soliton

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x y z : X} {b : ℝ}

theorem descend_segment {γ : ℝ → X} (hb : 0 < b) (hc : ContinuousOn γ (Icc 0 b))
    (hd : ∀ t ∈ Ioc 0 b, f (γ t) < f x)
    (he : γ b ∈ connectedComponentIn {w | f w < f x} z) :
    γ 0 ∈ closure (connectedComponentIn {w | f w < f x} z) := by
  let S := {w | f w < f x}
  have hsub : γ '' Ioc 0 b ⊆ connectedComponentIn S z := by
    rw [connectedComponentIn_eq he]
    exact (isPreconnected_Ioc.image γ (hc.mono Ioc_subset_Icc_self)).subset_connectedComponentIn
      ⟨b,right_mem_Ioc.mpr hb,rfl⟩ (by rintro _ ⟨t,ht,rfl⟩; exact hd t ht)
  apply closure_mono hsub
  have h₀ : (0:ℝ) ∈ closure (Ioc 0 b) := by rw [closure_Ioc hb.ne]; exact left_mem_Icc.mpr hb.le
  have hc' := (hc (0:ℝ) (left_mem_Icc.mpr hb.le)).mono Ioc_subset_Icc_self
  exact hc'.mem_closure h₀ (mapsTo_image _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : E → X} {v w : E}

def Slides (f : X → ℝ) (e : E → X) (u v : E) (b : ℝ) : Prop :=
  (∀ t ∈ Icc 0 b, ContinuousAt e (u + t • v)) ∧
  ∀ t ∈ Ioc 0 b, f (e (u + t • v)) < f (e u)

theorem Slides.mem_closure {u : E} (h : Slides f e u v b) (hb : 0 < b) (hu : f (e u) ≤ f x)
    (hend : e (u + b • v) ∈ connectedComponentIn {a | f a < f x} z) :
    e u ∈ closure (connectedComponentIn {a | f a < f x} z) := by
  have hc : Continuous (fun t : ℝ => u + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have he : ContinuousOn (fun t : ℝ => e (u + t • v)) (Icc 0 b) :=
    fun t ht => ((h.1 t ht).comp (f := fun t : ℝ => u + t • v) (hc.continuousAt (x := t))).continuousWithinAt
  simpa only [zero_smul,add_zero] using descend_segment hb he
    (fun t ht => (h.2 t ht).trans_le hu) hend

theorem descending_of_slides [LocallyPathConnectedSpace X] (hf : Continuous f)
    (ho : ∀ S ∈ 𝓝 (0:E), e '' S ∈ 𝓝 x) (hb : 0 < b)
    (he : f z < f x)
    (hv : ContinuousAt e (b • v)) (hw : ContinuousAt e (b • w))
    (hv' : e (b • v) ∈ connectedComponentIn {a | f a < f x} z)
    (hw' : e (b • w) ∈ connectedComponentIn {a | f a < f x} z)
    (h : ∀ᶠ u in 𝓝 (0:E), Slides f e u v b ∨ Slides f e u w b) : DescendingAt f x := by
  let C := connectedComponentIn {a | f a < f x} z
  have hc : IsOpen C := (isOpen_lt hf continuous_const).connectedComponentIn
  have hh (r : E) (hr : ContinuousAt e (b • r)) (hr' : e (b • r) ∈ C) :
      ∀ᶠ u in 𝓝 (0:E), e (u + b • r) ∈ C := by
    have ht : Tendsto (fun u : E => u + b • r) (𝓝 0) (𝓝 (b • r)) := by
      have ht : Continuous (fun u : E => u + b • r) := continuous_id.add continuous_const
      simpa only [zero_add] using (ht.continuousAt (x := 0)).tendsto
    exact ht (hr.preimage_mem_nhds (hc.mem_nhds hr'))
  refine ⟨z,he,?_⟩
  filter_upwards [ho _ (h.and ((hh v hv hv').and (hh w hw hw')))] with a ha
  obtain ⟨u,⟨hu,h₁,h₂⟩,rfl⟩ := ha
  exact fun hle => hu.elim (fun h => h.mem_closure hb hle h₁) (fun h => h.mem_closure hb hle h₂)

end AncientKRF.Soliton
end
