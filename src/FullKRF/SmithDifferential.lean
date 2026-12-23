import Mathlib.Data.ZMod.Basic

/-! # Augmented Alexander–Spanier cochains in characteristic two -/
noncomputable section
namespace AncientKRF.Paper.Smith
open Set Function
variable {X : Type*}
set_option maxHeartbeats 750000

abbrev Co (X : Type*) := List X → ZMod 2

theorem twice (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul]

theorem cancel (a b c : ZMod 2) : (a+b)+(a+c) = b+c := by
  rw [add_add_add_comm,twice,zero_add]

theorem twice_co (f : Co X) : f + f = 0 := funext fun _ => twice _

def front (x : X) (f : Co X) : Co X := fun l => f (x::l)

def d : Co X → Co X
  | _, [] => 0
  | f, x::l => f l + d (front x f) l

theorem d_add (f g : Co X) : d (f+g) = d f + d g := by
  funext l
  induction l generalizing f g with
  | nil => simp [d]
  | cons x l ih =>
    rw [d,show front x (f+g) = front x f + front x g from rfl,ih]
    simp only [Pi.add_apply,d]
    exact add_add_add_comm ..

theorem front_d (x : X) (f : Co X) : front x (d f) = f + d (front x f) := by
  funext l
  exact d.eq_2 f x l

theorem square (f : Co X) : d (d f) = 0 := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [d,front_d,d_add,Pi.add_apply,ih,Pi.zero_apply,add_zero,twice,Pi.zero_apply]

theorem d_congr {U : Set X} {f g : Co X} (h : ∀ l, (∀ y ∈ l, y ∈ U) → f l = g l)
    (l : List X) (hl : ∀ y ∈ l, y ∈ U) : d f l = d g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp hl
    rw [d,d,h l hl,ih (f := front x f) (g := front x g) _ hl]
    exact fun l h' => h _ (List.forall_mem_cons.mpr ⟨hx,h'⟩)

def pull (T : X → X) (f : Co X) : Co X := fun l => f (l.map T)

theorem d_pull (T : X → X) (f : Co X) : d (pull T f) = pull T (d f) := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [d,show front x (pull T f) = pull T (front (T x) f) from rfl,ih]
    simp only [pull,List.map_cons,d]

def transfer (T : X → X) (f : Co X) : Co X := f + pull T f

theorem transfer_add (T : X → X) (f g : Co X) :
    transfer T (f+g) = transfer T f + transfer T g := add_add_add_comm ..

theorem d_transfer (T : X → X) (f : Co X) :
    d (transfer T f) = transfer T (d f) := by rw [transfer,d_add,d_pull]; rfl

theorem transfer_apply (T : X → X) (f : Co X) (l : List X) :
    transfer T f l = f l + f (l.map T) := rfl

theorem transfer_twice {T : X → X} (h : Involutive T) (f : Co X) :
    transfer T (transfer T f) = 0 := by
  funext l
  simp only [transfer_apply,List.map_map,h.comp_self,List.map_id_fun,id_eq,Pi.zero_apply]
  rw [add_comm (f (l.map T)) (f l),twice]

end AncientKRF.Paper.Smith
end
