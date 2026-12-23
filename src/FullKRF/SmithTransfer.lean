import FullKRF.SmithContraction

/-! # Descent of local primitives across a continuous involution -/
noncomputable section
namespace AncientKRF.Paper.Smith
open Set Function
variable {X : Type*}
set_option maxHeartbeats 750000

open Filter Topology
variable [TopologicalSpace X] {T : X → X} {f g : Co X}

def Split (T : X → X) (f : Co X) :=
  ∀ K : Set X, IsCompact K → ∃ a b : Co X, ∀ x ∈ K, Near x f (d a + transfer T b)

omit [TopologicalSpace X] in
theorem transfer_zero (T : X → X) : transfer T 0 = 0 := by
  funext l
  rw [transfer_apply,Pi.zero_apply,Pi.zero_apply,zero_add]

theorem descend [ContractibleSpace X] (ht : Continuous T) (hi : Involutive T)
    (he : ∀ x, Near x (d f) (transfer T g)) (hg : Split T g) : Split T f := by
  intro K hk
  obtain ⟨L,hL,hl⟩ := contraction hk
  obtain ⟨a,b,hab⟩ := hg (L ∪ T '' L) (hL.union (hL.image ht))
  have hh (x) (hx : x ∈ L) : Near x (d (f + transfer T a)) 0 := by
    have h₁ := (hab x (Or.inl hx)).transfer (hab _ (Or.inr (mem_image_of_mem T hx))) ht
    rw [transfer_add,transfer_twice hi,add_zero] at h₁
    rw [d_add,d_transfer,Near.zero_iff]
    exact (he x).trans h₁
  obtain ⟨c,hc⟩ := hl _ hh
  refine ⟨c,a,?_⟩
  intro x hx
  have hh' := (hc x hx).add (Near.refl x (transfer T a))
  rwa [add_assoc,twice_co,add_zero] at hh'

def weight (a : X → ZMod 2) (f : Co X) : Co X
  | [] => 0
  | x::l => a x * f (x::l)

def Selects (T : X → X) (a : X → ZMod 2) :=
  ∀ x, T x ≠ x → a x + a (T x) = 1

def Steady (a : X → ZMod 2) (x : X) := ∀ᶠ y in 𝓝 x, a y = a x

theorem weighted_transfer [T2Space X] {a : X → ZMod 2} (ha : Selects T a) (ht : Continuous T)
    (h : ∀ x, Near x (transfer T (d f)) 0)
    (hp : ∀ x, T x = x → Near x (d f) 0) (x : X) :
    Near x (d f) (transfer T (weight a (d f))) := by
  have hh : Near x (d f) (pull T (d f)) := (Near.zero_iff ..).mp (h x)
  obtain ⟨U,hU,hu⟩ := hh
  have he : ∃ V ∈ 𝓝 x, ∀ l, (∀ y ∈ l, y ∈ V) →
      ∀ y ∈ l, T y = y → d f l = 0 := by
    by_cases hx : T x = x
    · obtain ⟨V,hV,hv⟩ := hp x hx
      exact ⟨V,hV,fun l hl _ _ _ => hv l hl⟩
    exact ⟨{y | T y ≠ y},(isOpen_ne_fun ht continuous_id).mem_nhds hx,
      fun _ hl y hy he => False.elim (hl y hy he)⟩
  obtain ⟨V,hV,hv⟩ := he
  refine ⟨U ∩ V,inter_mem hU hV,?_⟩
  rintro (_|⟨y,l⟩) hl
  · simp [transfer_apply,weight,d]
  have h' : d f (y::l) = d f (T y :: l.map T) :=
    hu _ fun z hz => (hl z hz).1
  rw [transfer_apply,List.map_cons,weight,weight,← h',← add_mul]
  by_cases hy : T y = y
  · rw [hv _ (fun z hz => (hl z hz).2) y (List.mem_cons_self ..) hy,mul_zero]
  rw [ha _ hy,one_mul]

theorem closed_weight {a : X → ZMod 2} {x : X} (h : Near x (d f) 0 ∨ Steady a x) :
    Near x (d (weight a (d f))) 0 := by
  rcases h with h|h
  · obtain ⟨U,hU,hu⟩ := h
    have hz : Near x (weight a (d f)) 0 := by
      refine ⟨U,hU,?_⟩
      rintro (_|⟨y,l⟩) hl
      · rfl
      rw [weight,hu _ hl,Pi.zero_apply,mul_zero]
    simpa only [d_zero] using hz.diff
  have hz : Near x (weight a (d f)) (fun l => a x * d f l) := by
    refine ⟨{y | a y = a x},h,?_⟩
    rintro (_|⟨y,l⟩) hl
    · simp [weight,d]
    rw [weight,show a y = a x from hl y (List.mem_cons_self ..)]
  have hs (g : Co X) (l : List X) : d (fun l => a x * g l) l = a x * d g l := by
    induction l generalizing g with
    | nil => simp [d]
    | cons y l ih =>
      rw [d,d,mul_add,← ih (front y g)]
      rfl
  have he : d (fun l => a x * d f l) = 0 := by
    funext l
    rw [hs,square,Pi.zero_apply,mul_zero]
  exact hz.diff.trans (Near.of_eq _ he)

theorem split_of_cover [T2Space X] [ContractibleSpace X] {ι : Type*}
    (ht : Continuous T) (hi : Involutive T) (S : Finset ι) (a : ι → X → ZMod 2)
    (ha : ∀ i, Selects T (a i))
    (h : ∀ x, Near x (transfer T (d f)) 0)
    (hp : ∀ x, T x = x → Near x (d f) 0)
    (hc : ∀ x, Near x (d f) 0 ∨ ∃ i ∈ S, Steady (a i) x) : Split T f := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    intro K hk
    obtain ⟨L,_,hl⟩ := contraction hk
    obtain ⟨b,hb⟩ := hl f (fun x _ => by simpa using hc x)
    exact ⟨b,0,by rw [transfer_zero,add_zero]; exact hb⟩
  | @insert i S _ ih =>
    have he := weighted_transfer (ha i) ht h hp
    apply descend ht hi he
    apply ih
    · intro x
      rw [← d_transfer]
      have hh := (he x).symm.diff
      rwa [square] at hh
    · intro x hx
      exact closed_weight (Or.inl (hp x hx))
    intro x
    rcases hc x with hh|⟨j,hj,hj'⟩
    · exact Or.inl (closed_weight (Or.inl hh))
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact Or.inl (closed_weight (Or.inr hj'))
    exact Or.inr ⟨j,hj,hj'⟩

end AncientKRF.Paper.Smith
end
