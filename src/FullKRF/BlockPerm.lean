import FullKRF.PointedCloseness
import Mathlib.GroupTheory.Perm.Sign

/-! # Permutations preserving the pairs in a complex frame -/
noncomputable section
open Equiv
namespace AncientKRF
namespace Paper
namespace FormPower
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {l : ℕ}


/-- The two entries of the i-th pair are ordered as (uᵢ, Juᵢ). -/
abbrev Slot (l : ℕ) := Fin l × Bool
abbrev Blocks (l : ℕ) := Perm (Fin l) × (Fin l → Perm Bool)

def shuffle (b : Blocks l) : Perm (Slot l) :=
  (prodCongrLeft fun _ : Bool => b.1) * (prodCongrRight b.2)

theorem shuffle_apply (b : Blocks l) (i : Fin l) (a : Bool) :
    shuffle b (i,a) = (b.1 i,b.2 i a) := rfl

theorem shuffle_injective : Function.Injective (shuffle (l := l)) := by
  intro b c he
  apply Prod.ext
  · apply Equiv.ext
    intro i
    exact congrArg Prod.fst (Equiv.congr_fun he (i,false))
  · funext i
    apply Equiv.ext
    intro a
    exact congrArg Prod.snd (Equiv.congr_fun he (i,a))

theorem shuffle_sign (b : Blocks l) :
    Perm.sign (shuffle b) = ∏ i, Perm.sign (b.2 i) := by
  rw [shuffle,map_mul,Perm.sign_prodCongrLeft,Perm.sign_prodCongrRight,
    Fintype.prod_bool,Int.units_mul_self,one_mul]

theorem shuffle_of_pairs (σ : Perm (Slot l))
    (h : ∀ i, (σ (i,false)).1 = (σ (i,true)).1) : σ ∈ Set.range shuffle := by
  let f (i : Fin l) := (σ (i,false)).1
  let g (i : Fin l) (a : Bool) := (σ (i,a)).2
  have hf (i : Fin l) (a : Bool) : (σ (i,a)).1 = f i := by
    cases a
    · rfl
    · exact (h i).symm
  have hi (i : Fin l) : Function.Injective (g i) := by
    intro a b he
    exact congrArg Prod.snd (σ.injective (Prod.ext ((hf i a).trans (hf i b).symm) he))
  have hg (i : Fin l) := (Finite.injective_iff_bijective (f := g i)).mp (hi i)
  have hj : Function.Injective f := by
    intro i j he
    obtain ⟨a,ha⟩ := (hg i).surjective (g j false)
    exact congrArg Prod.fst (σ.injective (Prod.ext ((hf i a).trans he) ha))
  let b : Blocks l :=
    (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hj),
     fun i => Equiv.ofBijective (g i) (hg i))
  refine ⟨b,Equiv.ext ?_⟩
  rintro ⟨i,a⟩
  exact Prod.ext (hf i a).symm rfl

theorem blocks_card (l : ℕ) :
    Fintype.card (Blocks l) = 2^l * Nat.factorial l := by
  simp [Blocks,Fintype.card_perm,mul_comm]

end FormPower

end Paper
end AncientKRF
end
