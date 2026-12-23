import KRFRank.DescendingSegments

/-! # The local sublevel test in a chart -/
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace AncientKRF.Soliton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ} {x v : E} {s b : ℝ}
variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {f : X → ℝ} {e : E → X} {p : X}

omit [LocallyPathConnectedSpace X] in
theorem Slides.endpoint (h : Slides f e 0 v b) (hb : 0 < b) :
    ContinuousAt e (b • v) ∧ f (e (b • v)) < f (e 0) := by
  simpa only [zero_add] using And.intro (h.1 b (right_mem_Icc.mpr hb.le)) (h.2 b (right_mem_Ioc.mpr hb))

theorem regular_descent (hf : Continuous f) (he : e 0 = p)
    (ho : ∀ S ∈ 𝓝 (0:E), e '' S ∈ 𝓝 p) (hc : ∀ᶠ u in 𝓝 (0:E), ContinuousAt e u)
    (hd : ContDiffAt ℝ 2 (f ∘ e) 0) (hv : fderiv ℝ (f ∘ e) 0 v < 0) :
    DescendingAt f p := by
  obtain ⟨b,hb,hs⟩ := slides_regular hc hd hv
  obtain ⟨hc',h₀⟩ := hs.self_of_nhds.endpoint hb
  rw [he] at h₀
  exact descending_of_slides hf ho hb h₀ hc' hc' (mem_connectedComponentIn h₀)
    (mem_connectedComponentIn h₀) (hs.mono (fun _ h => Or.inl h))

theorem paired_descent (hf : Continuous f) (he : e 0 = p)
    (ho : ∀ S ∈ 𝓝 (0:E), e '' S ∈ 𝓝 p) (hc : ∀ᶠ u in 𝓝 (0:E), ContinuousAt e u)
    (hd : ContDiffAt ℝ 2 (f ∘ e) 0) (hv : quadDeriv (f ∘ e) 0 v < 0)
    (h₀ : fderiv ℝ (f ∘ e) 0 v = 0)
    (hp : ∀ b > (0:ℝ), ∃ S : Set X, IsPreconnected S ∧ e (b • v) ∈ S ∧ e (b • (-v)) ∈ S ∧
      ∀ q ∈ S, f q = f (e (b • v))) : DescendingAt f p := by
  obtain ⟨b,hb,hs,h⟩ := slides_negative hc hd hv
  obtain ⟨hc',hz⟩ := (h h₀).1.endpoint hb
  rw [he] at hz
  obtain ⟨S,hS,h₁,h₂,h₃⟩ := hp b hb
  refine descending_of_slides hf ho hb hz hc' ((h h₀).2.endpoint hb).1
    (mem_connectedComponentIn hz) ?_ hs
  exact hS.subset_connectedComponentIn h₁ (fun q hq => (h₃ q hq).trans_lt hz) h₂

end AncientKRF.Soliton
end
