import FullKRF.SmithDifferential
import Mathlib.Tactic.Abel

/-! # The prism operator and control on small tuples -/
noncomputable section
namespace AncientKRF.Paper.Smith
open Set Function
variable {X : Type*}
set_option maxHeartbeats 750000

variable (p q : X → X)

def prism : Co X → Co X
  | _, [] => 0
  | f, x::l => f (p x :: q x :: l.map q) + prism (front (p x) f) l

theorem prism_add (f g : Co X) : prism p q (f+g) = prism p q f + prism p q g := by
  funext l
  induction l generalizing f g with
  | nil => simp [prism]
  | cons x l ih =>
    rw [prism,show front (p x) (f+g) = front (p x) f + front (p x) g from rfl,ih]
    simp only [Pi.add_apply,prism]
    exact add_add_add_comm ..

theorem front_prism (x : X) (f : Co X) :
    front x (prism p q f) =
      pull q (front (q x) (front (p x) f)) + prism p q (front (p x) f) := by
  funext l
  rw [front,prism]
  rfl

theorem formula (f : Co X) :
    d (prism p q f) + prism p q (d f) = pull p f + pull q f := by
  funext l
  induction l generalizing f with
  | nil => simp [d,prism,pull,twice]
  | cons x l ih =>
    have h := ih (front (p x) f)
    simp only [Pi.add_apply,pull,front] at h
    rw [Pi.add_apply,d,front_prism,d_add,d_pull,prism,front_d,prism_add,
      d.eq_2 f (p x),d.eq_2 (front (p x) f) (q x)]
    simp only [Pi.add_apply,pull,front,List.map_cons]
    calc
      _ = (d (prism p q (front (p x) f)) l + prism p q (d (front (p x) f)) l) +
          f (q x :: l.map q) + f (p x :: l.map q) +
          (prism p q f l + prism p q f l) +
          (d (front (q x) (front (p x) f)) (l.map q) +
            d (front (q x) (front (p x) f)) (l.map q)) := by abel
      _ = _ := by
        rw [h,twice,twice,add_zero,add_zero,add_right_comm _ (f (q x :: l.map q)),
          add_assoc (f (p x :: l.map p)),twice,add_zero]

theorem prism_vanish {U : Set X} (f : Co X) (h : ∀ l, (∀ y ∈ l, y ∈ U) → f l = 0)
    (l : List X) (hl : ∀ y ∈ l, p y ∈ U ∧ q y ∈ U) : prism p q f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨⟨hx,hx'⟩,hl⟩ := List.forall_mem_cons.mp hl
    rw [prism,ih (front (p x) f) _ hl,add_zero]
    · apply h
      simp only [List.forall_mem_cons,List.forall_mem_map]
      exact ⟨hx,hx',fun y hy => (hl y hy).2⟩
    exact fun l h' => h _ (List.forall_mem_cons.mpr ⟨hx,h'⟩)

end AncientKRF.Paper.Smith
end
