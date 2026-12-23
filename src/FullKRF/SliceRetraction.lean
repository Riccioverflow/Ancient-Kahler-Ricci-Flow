import FullKRF.HomotopySteps
import Mathlib.Topology.Homotopy.Lifting

/-! # Uniform compact support for the homotopies of compact slices -/
noncomputable section
open Set Filter ContinuousMap
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Soul
universe u v w
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
variable {X : Type u} [TopologicalSpace X] {M : Type v} [TopologicalSpace M]
    {N : Type w} [TopologicalSpace N]

variable {A E : Type*} [TopologicalSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The entire track of the deformation belongs to a single compact set.
It is chosen before either the simply connected test space or its map. -/
theorem move_to_slice {q : A × E → M} (hq : IsCoveringMap q)
    (hs : Function.Surjective q) (hp : IsProperMap q) (v : E)
    {K : Set M} (hK : IsCompact K) :
    ∃ L : Set M, IsCompact L ∧ ∀ (Z : Type u) [TopologicalSpace Z]
      [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z],
      Shrinks Z K (Set.range fun a => q (a,v)) L := by
  let D : unitInterval × (A × E) → M :=
    fun z => q (z.2.1,(1-(z.1:ℝ)) • z.2.2 + (z.1:ℝ) • v)
  have hd : Continuous D := hq.continuous.comp (by fun_prop)
  let L := D '' (univ ×ˢ (q ⁻¹' K))
  have hc : IsCompact L := (isCompact_univ.prod (hp.isCompact_preimage hK)).image hd
  refine ⟨L,hc,?_⟩
  intro Z _ _ _ f hf
  obtain ⟨z₀⟩ := (inferInstance : Nonempty Z)
  obtain ⟨a₀,ha₀⟩ := hs (f z₀)
  obtain ⟨u,⟨_,hu⟩,_⟩ := hq.existsUnique_continuousMap_lifts f z₀ a₀ ha₀
  let g : C(Z,M) :=
    ⟨fun z => q ((u z).1,v),hq.continuous.comp (u.continuous.fst.prodMk continuous_const)⟩
  let H : f.Homotopy g :=
    { toFun := fun z => D (z.1,u z.2)
      continuous_toFun := hd.comp (continuous_fst.prodMk (u.continuous.comp continuous_snd))
      map_zero_left := by
        intro z
        simpa [D] using (show q (u z) = f z from congrFun hu z)
      map_one_left := by intro z; simp [D,g] }
  refine ⟨g,fun z => ⟨(u z).1,rfl⟩,H,fun z => ?_⟩
  refine ⟨(z.1,u z.2),⟨mem_univ _,?_⟩,rfl⟩
  change q (u z.2) ∈ K
  rw [show q (u z.2) = f z.2 from congrFun hu z.2]
  exact hf z.2

theorem Shrinks.pull {S T U : Set N} {s t r : Set M}
    (h : Shrinks X S T U)
    {a : M → N} {b : N → M}
    (ha : ContinuousOn a s) (ha' : MapsTo a s S)
    (hb : ContinuousOn b U) (hb' : MapsTo b U r)
    (ht : MapsTo b T t) (hinv : Set.LeftInvOn b a s) : Shrinks X s t r := by
  intro f hf
  let g : C(X,N) := ⟨a ∘ f,ha.comp_continuous f.continuous hf⟩
  obtain ⟨g',hg',H⟩ := h g fun x => ha' (hf x)
  have hu (x : X) : g' x ∈ U := by
    obtain ⟨K,hK⟩ := H
    simpa using hK (1,x)
  let f' : C(X,M) := ⟨b ∘ g',hb.comp_continuous g'.continuous hu⟩
  exact ⟨f',fun x => ht (hg' x),H.map hb hb' (fun x => hinv (hf x)) (fun _ => rfl)⟩

theorem Vanishes.push {s U : Set M} (h : Vanishes X s U)
    {a : M → N} (ha : ContinuousOn a U) {f : C(X,M)} (hf : ∀ x, f x ∈ s)
    {g : C(X,N)} (he : ∀ x, a (f x) = g x) : g.Nullhomotopic := by
  obtain ⟨p,hp⟩ := h f hf
  obtain ⟨K,_⟩ := hp.map ha (mapsTo_univ _ _) he
    (q := ContinuousMap.const X (a p)) (fun _ => rfl)
  exact ⟨a p,⟨K⟩⟩

end Soul

end Paper
end AncientKRF
end
