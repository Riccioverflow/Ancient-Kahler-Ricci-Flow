import FullKRF.FiniteActions
import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Group.TransferInstance

/-! # Finite lists of subgroup images up to conjugation for bounded group order -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Conjugacy
set_option maxHeartbeats 850000

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]


def Related (S T : Set G) : Prop := ∃ a : G, ∀ x, x ∈ S ↔ a⁻¹ * x * a ∈ T

variable {S T U : Set G}

theorem Related.symm (h : Related S T) : Related T S := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a⁻¹,fun x => ?_⟩
  simpa [mul_assoc] using
    (ha (a*x*a⁻¹)).symm

theorem Related.trans (h : Related S T) (k : Related T U) : Related S U := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a*b,fun x => by simpa only [mul_inv_rev,mul_assoc] using (ha x).trans (hb _)⟩

theorem related_of_intertwining {Γ : Type*} [Group Γ] {ρ σ : Γ →* G} {a : G}
    (h : ∀ i, ρ i * a = a * σ i) : Related (range ρ) (range σ) := by
  refine ⟨a,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,by rw [mul_assoc,h,inv_mul_cancel_left]⟩
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    have he : ρ i * a = x * a := by rw [h,hi,mul_assoc,mul_inv_cancel_left]
    exact mul_right_cancel he

theorem FiniteActions.representatives (h : FiniteActions G) (Γ : Type) [Group Γ] [Fintype Γ] :
    ∃ s : Set (Set G), s.Finite ∧ ∀ ρ : Γ →* G, ∃ S ∈ s, Related (range ρ) S := by
  obtain ⟨n,c,hc⟩ := h Γ
  have he (i : range c) : ∃ ρ : Γ →* G, c ρ = i.val := i.property
  choose f hf using he
  refine ⟨range (fun i => range (f i)),finite_range _,fun ρ => ?_⟩
  let i : range c := ⟨c ρ,mem_range_self ρ⟩
  obtain ⟨a,ha⟩ := hc ρ (f i) (hf i).symm
  exact ⟨_,mem_range_self i,related_of_intertwining ha⟩

theorem FiniteActions.of_order (h : FiniteActions G) (X : Type) [Fintype X] :
    ∃ s : Set (Set G), s.Finite ∧ ∀ (Γ : Type*) [Group Γ] (_e : X ≃ Γ) (ρ : Γ →* G),
      ∃ S ∈ s, Related (range ρ) S := by
  have : Finite (Group (X)) := by
    let f (g : Group X) := (letI := g; HMul.hMul : X → X → X)
    exact Finite.of_injective f (fun _ _ he => Group.ext he)
  have he (g : Group (X)) : ∃ s : Set (Set G), s.Finite ∧
      ∀ ρ : X →* G, ∃ S ∈ s, Related (range ρ) S :=
    h.representatives (X)
  choose s hs hrep using he
  refine ⟨⋃ g, s g,finite_iUnion hs,?_⟩
  intro Γ _ e ρ
  let g := e.group
  let : Group X := g
  let φ : X ≃* Γ := e.mulEquiv
  obtain ⟨S,hS,hρ⟩ := hrep g (ρ.comp φ.toMonoidHom)
  refine ⟨S,mem_iUnion.mpr ⟨g,hS⟩,?_⟩
  have hh : range (ρ.comp φ.toMonoidHom) = range ρ :=
    φ.surjective.range_comp ρ
  rwa [hh] at hρ

theorem FiniteActions.bounded (h : FiniteActions G) (N : ℕ) :
    ∃ s : Set (Set G), s.Finite ∧ ∀ (Γ : Type*) [Group Γ] [Finite Γ],
      Nat.card Γ ≤ N → ∀ ρ : Γ →* G, ∃ S ∈ s, Related (range ρ) S := by
  choose s hs hrep using fun k => h.of_order (Fin k)
  refine ⟨⋃ k ∈ Iic N, s k,(finite_Iic N).biUnion fun k _ => hs k,?_⟩
  intro Γ _ _ hk ρ
  let : Fintype Γ := Fintype.ofFinite Γ
  rw [Nat.card_eq_fintype_card] at hk
  obtain ⟨S,hS,hρ⟩ := hrep _ Γ (Fintype.equivFin Γ).symm ρ
  exact ⟨S,mem_iUnion₂.mpr ⟨_,hk,hS⟩,hρ⟩

end Conjugacy

end Paper
end AncientKRF
end
