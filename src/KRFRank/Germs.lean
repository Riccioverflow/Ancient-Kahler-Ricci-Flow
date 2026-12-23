import Mathlib.Topology.Homotopy.Lifting

/-! # Topology on germs which are determined by their value

The application uses the value together with the differential as the
target. No topology on the set of these data is needed. -/
noncomputable section
open Set Filter
open scoped Topology

namespace AncientKRF.Continuation

variable {X Y : Type*} [TopologicalSpace X]
  {P : X → (X → Y) → Prop} {V W : Set X} {f g : X → Y} {x : X}


def Branch (P : X → (X → Y) → Prop) (V : Set X) (f : X → Y) : Prop :=
  ∀ x ∈ V, P x f

structure System (P : X → (X → Y) → Prop) : Prop where
  exists_at : ∀ x, ∃ f, P x f
  stable : ∀ {x f}, P x f → ∀ᶠ y in 𝓝 x, P y f
  unique : ∀ {x f g}, P x f → P x g → f x = g x → f =ᶠ[𝓝 x] g
  extend : ∀ x : X, ∃ V : Set X, x ∈ V ∧ IsOpen V ∧
    (∀ y ∈ V, ∀ f, P y f → ∃ g, Branch P V g ∧ g y = f y) ∧
    (∀ f g, Branch P V f → Branch P V g → ∀ y ∈ V, f y = g y → EqOn f g V)

structure State (P : X → (X → Y) → Prop) where
  base : X
  value : Y
  realized : ∃ f, P base f ∧ f base = value

omit [TopologicalSpace X] in
theorem State.ext {a b : State P} (h : a.base = b.base) (k : a.value = b.value) : a = b := by
  cases a
  cases b
  congr

def germ (P : X → (X → Y) → Prop) (x : X) (f : X → Y) (h : P x f) : State P :=
  ⟨x,f x,f,h,rfl⟩

def Along (U : Set (State P)) : Prop :=
  ∀ x f (hx : P x f), germ P x f hx ∈ U → ∀ᶠ y in 𝓝 x, ∀ hy : P y f, germ P y f hy ∈ U

instance : TopologicalSpace (State P) where
  IsOpen := Along
  isOpen_univ := fun _ _ _ _ => Eventually.of_forall fun _ _ => trivial
  isOpen_inter := by
    intro A B hA hB x f hx h
    filter_upwards [hA x f hx h.1,hB x f hx h.2] with y ha hb hy
    exact ⟨ha hy,hb hy⟩
  isOpen_sUnion := by
    intro A hA x f hx h
    obtain ⟨U,hU,hu⟩ := mem_sUnion.mp h
    filter_upwards [hA U hU x f hx hu] with y hy hz
    exact mem_sUnion.mpr ⟨U,hU,hy hz⟩

def sheet (P : X → (X → Y) → Prop) (V : Set X) (f : X → Y) : Set (State P) :=
  {a | a.base ∈ V ∧ a.value = f a.base}

theorem System.open_sheet (h : System P) (hV : IsOpen V) (hf : Branch P V f) :
    IsOpen (sheet P V f) := by
  change Along _
  intro x g hx hg
  change x ∈ V ∧ g x = f x at hg
  filter_upwards [hV.mem_nhds hg.1,h.unique hx (hf x hg.1) hg.2] with y hy he _
  exact ⟨hy,he⟩

theorem System.open_iff (h : System P) (hV : IsOpen V) (hf : Branch P V f) (hw : W ⊆ V) :
    IsOpen W ↔ IsOpen (State.base ⁻¹' W ∩ sheet P V f) := by
  constructor
  · intro ho
    have hu : IsOpen ((State.base (P := P)) ⁻¹' W) := by
      change Along _
      intro x f hx h
      filter_upwards [ho.mem_nhds (show x ∈ W from h)] with y hy _
      exact hy
    exact hu.inter (h.open_sheet hV hf)
  · intro ho
    change Along _ at ho
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hp := hf x (hw hx)
    filter_upwards [ho x f hp ⟨hx,hw hx,rfl⟩,h.stable hp] with y hy hy'
    exact (hy hy').1

end AncientKRF.Continuation
end
