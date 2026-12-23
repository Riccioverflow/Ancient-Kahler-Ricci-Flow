import KRFRank.UniformGerms

/-! # Equality of local continuations along a connected family of centres -/
noncomputable section
open Set Filter
open scoped Topology

namespace AncientKRF.Continuation
variable {X Y : Type*} [MetricSpace X] {r : ℝ}
  {P : X → (X → Y) → Prop} {x : X} {f g : X → Y}

namespace UniformExtension
variable {u v : X → Y × Set (X → Y)}


theorem along [LocallyConnectedSpace X] {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] (h : UniformExtension r P) {d : T → X} (hd : Continuous d)
    (hf : ∀ t, P (d t) f) (hg : ∀ t, P (d t) g)
    {t₀ : T} (he : f =ᶠ[𝓝 (d t₀)] g) (t : T) : f =ᶠ[𝓝 (d t)] g := by
  let U := {t | f =ᶠ[𝓝 (d t)] g}
  have ho : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact hd.continuousAt (eventually_eventually_nhds.mpr (show f =ᶠ[𝓝 (d z)] g from hz))
  have hc : IsOpen Uᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have h₁ : ∀ᶠ x in 𝓝 (d z), P x f := (h.valid (hf z)).mono fun _ hx => hx.1
    have h₂ : ∀ᶠ x in 𝓝 (d z), P x g := (h.valid (hg z)).mono fun _ hx => hx.1
    obtain ⟨V,hV,hv,hz',hconn⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : LocallyConnectedSpace X) _ _ (h₁.and h₂)
    refine mem_of_superset (hd.continuousAt (hv.mem_nhds hz')) ?_
    intro y hy e
    have he' := h.unique hv hconn.2 (show d y ∈ V from hy)
      (f := f) (g := g) (fun x hx => (hV hx).1) (fun x hx => (hV hx).2) e
    exact hz (he'.eventuallyEq_of_mem (hv.mem_nhds hz'))
  have hu : U = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hc,ho⟩ ⟨t₀,he⟩
  exact show t ∈ U by rw [hu]; trivial

end UniformExtension
end AncientKRF.Continuation
end
