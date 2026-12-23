import KRFRank.NoPass

/-! # Global minimality and uniqueness of a strict local minimum -/
noncomputable section
open Set Filter
open scoped Topology

namespace AncientKRF.Soliton

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x y : X} {a : ℝ}

theorem DescendingAt.not_min (hd : DescendingAt f x) : ¬ IsLocalMin f x := by
  rintro hm
  obtain ⟨z,_,h⟩ := hd
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff_nhds.mp (h.self_of_nhds le_rfl) _ hm
  exact (show f w < f x from connectedComponentIn_subset _ z hw').not_ge hw

theorem NoPass.closed_level (hn : NoPass f) (hf : Continuous f) (a : ℝ) :
    IsClosed {z | f z = a ∧ IsLocalMin f z} := by
  let C := {z | f z = a ∧ IsLocalMin f z}
  apply isClosed_of_closure_subset
  intro z hz
  have he : f z = a := closure_minimal (s := C) (fun _ h => h.1)
    (isClosed_eq hf continuous_const) hz
  refine ⟨he,?_⟩
  rcases hn z with hm | ⟨u,_,hu⟩
  · exact hm
  obtain ⟨p,hp,hp'⟩ := mem_closure_iff_nhds.mp hz _ hu
  have hep : f p = f z := hp'.1.trans he.symm
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff_nhds.mp (hp hep.le) _ hp'.2
  exact ((show f w < f z from connectedComponentIn_subset _ u hw').not_ge
    (hep.symm.le.trans hw)).elim

variable [LocallyPathConnectedSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

theorem NoPass.global_min (hn : NoPass f) (hf : Continuous f) (hm : IsLocalMin f x)
    (y : X) : f x ≤ f y := by
  by_contra! hlt
  have ho (z) (hz : f z = f x ∧ IsLocalMin f z) :
      ∀ᶠ w in 𝓝 z, f w ≤ f x → f w = f x ∧ IsLocalMin f w := by
    have hu : ∀ᶠ w in 𝓝 z, f x ≤ f w := hz.1 ▸ (show ∀ᶠ w in 𝓝 z, f z ≤ f w from hz.2)
    filter_upwards [eventually_eventually_nhds.mpr hu] with w hw
    intro hw'
    exact ⟨le_antisymm hw' hw.self_of_nhds,hw.mono fun _ h => hw'.trans h⟩
  obtain ⟨r,hr,hl⟩ := sublevel_separation hf (hn.closed_level hf (f x))
    (x := x) (a := f x) ⟨rfl,hm⟩
    (show y ∉ {z | f z = f x ∧ IsLocalMin f z} from fun h => hlt.ne h.1) hlt.le ho
  exact hr.not_ge ((le_csInf (reachable_nonempty hf x y) hl).trans (hn.no_barrier hf hlt.le))

theorem NoPass.unique_min (hn : NoPass f) (hf : Continuous f)
    (hm : ∀ᶠ z in 𝓝 x, f z ≤ f x → z = x) (hy : f y ≤ f x) : y = x := by
  by_contra he
  obtain ⟨r,hr,hl⟩ := sublevel_separation hf (C := {x}) isClosed_singleton (x := x) (mem_singleton x)
    (show y ∉ ({x} : Set X) from he) hy (by rintro _ rfl; exact hm)
  exact hr.not_ge ((le_csInf (reachable_nonempty hf x y) hl).trans (hn.no_barrier hf hy))

end AncientKRF.Soliton
end
