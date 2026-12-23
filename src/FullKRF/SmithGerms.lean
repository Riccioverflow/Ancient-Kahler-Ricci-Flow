import FullKRF.SmithPrism
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Clopen

/-! # Local equality and homotopy of cochains on small tuples -/
noncomputable section
namespace AncientKRF.Paper.Smith
open Set Function
variable {X : Type*}
set_option maxHeartbeats 750000

open Filter Topology
variable [TopologicalSpace X] {f g h i : Co X} {x : X} {T : X → X}

/-- Equality on all tuples from some neighborhood of x, including the empty tuple. -/
def Near (x : X) (f g : Co X) : Prop :=
  ∃ U ∈ 𝓝 x, ∀ l, (∀ y ∈ l, y ∈ U) → f l = g l

theorem Near.refl (x : X) (f : Co X) : Near x f f :=
  ⟨univ,univ_mem,fun _ _ => rfl⟩

theorem Near.of_eq (x : X) (h : f = g) : Near x f g := h ▸ Near.refl x f

theorem Near.symm (hf : Near x f g) : Near x g f := by
  obtain ⟨U,hU,hu⟩ := hf
  exact ⟨U,hU,fun l hl => (hu l hl).symm⟩

theorem Near.trans (hf : Near x f g) (hg : Near x g h) : Near x f h := by
  obtain ⟨U,hU,hu⟩ := hf
  obtain ⟨V,hV,hv⟩ := hg
  exact ⟨U ∩ V,inter_mem hU hV,fun l hl =>
    (hu l fun y hy => (hl y hy).1).trans (hv l fun y hy => (hl y hy).2)⟩

theorem Near.add (hf : Near x f g) (hg : Near x h i) : Near x (f+h) (g+i) := by
  obtain ⟨U,hU,hu⟩ := hf
  obtain ⟨V,hV,hv⟩ := hg
  exact ⟨U ∩ V,inter_mem hU hV,fun l hl =>
    congrArg₂ (· + ·) (hu l fun y hy => (hl y hy).1) (hv l fun y hy => (hl y hy).2)⟩

theorem Near.diff (hf : Near x f g) : Near x (d f) (d g) := by
  obtain ⟨U,hU,hu⟩ := hf
  exact ⟨U,hU,d_congr hu⟩

theorem Near.pullback (hf : Near (T x) f g) (ht : Continuous T) :
    Near x (pull T f) (pull T g) := by
  obtain ⟨U,hU,hu⟩ := hf
  refine ⟨T ⁻¹' U,ht.continuousAt.preimage_mem_nhds hU,fun l hl => hu _ ?_⟩
  exact List.forall_mem_map.mpr hl

theorem Near.transfer (hf : Near x f g) (hf' : Near (T x) f g) (ht : Continuous T) :
    Near x (Smith.transfer T f) (Smith.transfer T g) :=
  hf.add (hf'.pullback ht)

theorem Near.point (hf : Near x f g) : f [x] = g [x] := by
  obtain ⟨U,hU,hu⟩ := hf
  exact hu _ (by simpa using mem_of_mem_nhds hU)

theorem Near.zero_iff (f g : Co X) : Near x (f+g) 0 ↔ Near x f g := by
  constructor
  · intro h
    have hh := h.add (Near.refl x g)
    rwa [add_assoc,twice_co,add_zero,zero_add] at hh
  intro h
  have hh := h.add (Near.refl x g)
  rwa [twice_co] at hh

omit [TopologicalSpace X] in
theorem d_zero : d (0 : Co X) = 0 := by
  have hh := d_add (0 : Co X) 0
  simpa only [zero_add,twice_co] using hh

theorem Near.prism {p q : X → X} (hp : Continuous p) (hq : Continuous q)
    {U : Set X} (ho : IsOpen U) (ha : p x ∈ U) (hb : q x ∈ U)
    (hf : ∀ l, (∀ y ∈ l, y ∈ U) → d f l = 0) :
    Near x (pull p f + pull q f) (d (Smith.prism p q f)) := by
  rw [← formula]
  refine ⟨p ⁻¹' U ∩ q ⁻¹' U,inter_mem ((ho.preimage hp).mem_nhds ha)
    ((ho.preimage hq).mem_nhds hb),?_⟩
  intro l hl
  rw [Pi.add_apply,prism_vanish p q _ hf l hl,add_zero]

end AncientKRF.Paper.Smith
end
