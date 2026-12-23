import FullKRF.SmithTransfer
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Topology.Order.OrderClosed

/-! # Singleton cochains and finite real coordinates for involutions -/
noncomputable section
namespace AncientKRF.Paper.Smith
open Set Function
variable {X : Type*}
set_option maxHeartbeats 750000

open Filter Topology
variable {T : X → X}

def mark (a : X → ZMod 2) : Co X
  | [x] => a x
  | _ => 0

theorem support (f : Co X) (l : List X)
    (h : ∀ m : List X, m.length + 1 = l.length → f m = 0) : d f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [d,h l rfl,zero_add]
    exact ih _ fun m hm => h _ (congrArg Nat.succ hm)

theorem mark_transfer (a : X → ZMod 2) (T : X → X) :
    transfer T (mark a) = mark (fun x => a x + a (T x)) := by
  funext l
  match l with
  | [] => simp [mark,transfer_apply]
  | [_] => rfl
  | _::_::_ => simp [mark,transfer_apply]

theorem split_choice (T : X → X) (hi : Involutive T) :
    ∃ a : X → ZMod 2, Selects T a := by
  classical
  let : LinearOrder X := linearOrderOfSTO WellOrderingRel
  refine ⟨fun x => if x < T x then 1 else 0,fun x hx => ?_⟩
  rcases lt_or_gt_of_ne hx with h|h
  · simp [hi x,h,h.asymm]
  simp [hi x,h,h.asymm]

variable [TopologicalSpace X]

theorem mark_closed {x : X} {a : X → ZMod 2} (h : Steady a x) :
    Near x (d (mark a)) 0 := by
  refine ⟨{y | a y = a x},h,?_⟩
  intro l hl
  by_cases he : l.length = 2
  · obtain ⟨u,v,rfl⟩ := List.length_eq_two.mp he
    have hu : a u = a x := hl _ (by simp : u ∈ [u,v])
    have hv : a v = a x := hl _ (by simp : v ∈ [u,v])
    simp [d,front,mark,hu,hv,twice]
  apply support
  rintro (_|⟨y,_|⟨z,m⟩⟩) hm
  · rfl
  · exact False.elim (he hm.symm)
  rfl

theorem choice_for {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderClosedTopology R]
    (ht : Continuous T) (hi : Involutive T) {f : X → R} (hf : Continuous f) :
    ∃ a : X → ZMod 2, Selects T a ∧ ∀ x, f x ≠ f (T x) → Steady a x := by
  obtain ⟨b,hb⟩ := split_choice T hi
  let a := fun x => if f x < f (T x) then (1 : ZMod 2) else
    if f (T x) < f x then 0 else b x
  refine ⟨a,?_,?_⟩
  · intro x hx
    rcases lt_trichotomy (f x) (f (T x)) with h|h|h
    · simp [a,hi x,h,h.asymm]
    · simpa only [a,hi x,h,lt_self_iff_false,ite_false] using hb x hx
    simp [a,hi x,h,h.asymm]
  intro x hx
  rcases lt_or_gt_of_ne hx with h|h
  · have hh : ∀ᶠ y in 𝓝 x, f y < f (T y) := (isOpen_lt hf (hf.comp ht)).mem_nhds h
    exact hh.mono fun y hy => by simp [a,h,hy]
  have hh : ∀ᶠ y in 𝓝 x, f (T y) < f y := (isOpen_lt (hf.comp ht) hf).mem_nhds h
  exact hh.mono fun y hy => by simp [a,h,hy,h.asymm,hy.asymm]

end AncientKRF.Paper.Smith
end
