import FullKRF.SmithGerms
import Mathlib.Topology.Homotopy.Contractible

/-! # Primitives on compact sets swept out by a contraction -/
noncomputable section
namespace AncientKRF.Paper.Smith
open Set Function
variable {X : Type*}
set_option maxHeartbeats 750000

open Filter Topology
variable [TopologicalSpace X] {K : Set X} {f g : Co X}

theorem constant_primitive {p : X} (h : Near p (d f) 0) :
    ∃ a : Co X, pull (fun _ => p) f = d a := by
  let T := fun _ : X => p
  refine ⟨front p (pull T f),?_⟩
  have hh : front p (d (pull T f)) = 0 := by
    rw [d_pull]
    obtain ⟨U,hU,hu⟩ := h
    funext l
    exact hu ((p::l).map T) (List.forall_mem_map.mpr fun _ _ => mem_of_mem_nhds hU)
  rw [front_d] at hh
  have he := congrArg (fun a => a + d (front p (pull T f))) hh
  simpa only [add_assoc,twice_co,add_zero,zero_add,T] using he

def Primitive (K : Set X) (f : Co X) := ∃ a : Co X, ∀ x ∈ K, Near x f (d a)

theorem Primitive.add (hf : Primitive K f) (hg : Primitive K g) : Primitive K (f+g) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun x hx => by rw [d_add]; exact (ha x hx).add (hb x hx)⟩

theorem vary {Y : Type*} [TopologicalSpace Y] {H : Y → X → X}
    (hc : Continuous (uncurry H)) (hk : IsCompact K)
    {t : Y} (h : ∀ x ∈ K, Near (H t x) (d f) 0) :
    ∀ᶠ s in 𝓝 t, Primitive K (pull (H t) f + pull (H s) f) := by
  let W := {z : Y × X | ∃ U : Set X, IsOpen U ∧ H t z.2 ∈ U ∧ H z.1 z.2 ∈ U ∧
    ∀ l, (∀ y ∈ l, y ∈ U) → d f l = 0}
  have hp (s) : Continuous (H s) := hc.comp (continuous_const.prodMk continuous_id)
  have ho : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨U,hU,ha,hb,hf⟩
    filter_upwards [(hU.preimage ((hp t).comp continuous_snd)).mem_nhds ha,
      (hU.preimage hc).mem_nhds hb] with z' h₁ h₂
    exact ⟨U,hU,h₁,h₂,hf⟩
  have hw : ({t} : Set Y) ×ˢ K ⊆ W := by
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    obtain rfl : s = t := hs
    obtain ⟨U,hU,hu⟩ := h x hx
    obtain ⟨V,hv,hV,hy⟩ := mem_nhds_iff.mp hU
    exact ⟨V,hV,hy,hy,fun l hl => hu _ fun y h' => hv (hl y h')⟩
  obtain ⟨U,V,hU,_,hu,hv,hUV⟩ := generalized_tube_lemma isCompact_singleton hk ho hw
  filter_upwards [hU.mem_nhds (hu (mem_singleton t))] with s hs
  refine ⟨prism (H t) (H s) f,fun x hx => ?_⟩
  obtain ⟨A,hA,ha,hb,hf⟩ := hUV (show (s,x) ∈ U ×ˢ V from ⟨hs,hv hx⟩)
  exact Near.prism (hp t) (hp s) hA ha hb hf

theorem contraction [ContractibleSpace X] (hk : IsCompact K) :
    ∃ L : Set X, IsCompact L ∧ ∀ f : Co X, (∀ x ∈ L, Near x (d f) 0) → Primitive K f := by
  obtain ⟨p,⟨H⟩⟩ := id_nullhomotopic X
  let A : unitInterval → X → X := fun t x => H (t,x)
  have hc : Continuous (uncurry A) := H.continuous
  refine ⟨insert p (H '' (univ ×ˢ K)),((isCompact_univ.prod hk).image H.continuous).insert p,?_⟩
  intro f h
  let P := fun s t : unitInterval => Primitive K (pull (A s) f + pull (A t) f)
  have hv (t) : ∀ᶠ s in 𝓝 t, P t s ∧ P s t := by
    have hh := vary hc hk (t := t) (f := f) fun x hx =>
      h _ (Or.inr (mem_image_of_mem H (show (t,x) ∈ univ ×ˢ K from ⟨trivial,hx⟩)))
    filter_upwards [hh] with s hs
    exact ⟨hs,by unfold P; rw [add_comm]; exact hs⟩
  have ht : IsTrans unitInterval P := by
    constructor
    intro s t u h₁ h₂
    have hh := Primitive.add h₁ h₂
    rwa [← add_assoc,add_assoc (pull (A s) f),twice_co,add_zero] at hh
  have hh : Primitive K (pull (A 0) f + pull (A 1) f) :=
    PreconnectedSpace.induction₂' P hv ht 0 1
  have h₀ : pull (A 0) f = f := by
    rw [show A 0 = id from funext fun x => H.apply_zero x]
    funext l
    simp [pull]
  obtain ⟨a,ha⟩ := constant_primitive (h p (mem_insert _ _))
  rw [h₀,show A 1 = fun _ => p from funext fun x => H.apply_one x,ha] at hh
  have hb : Primitive K (d a) := ⟨a,fun x _ => Near.refl x _⟩
  have hh' := hh.add hb
  rwa [add_assoc,twice_co,add_zero] at hh'

end AncientKRF.Paper.Smith
end
