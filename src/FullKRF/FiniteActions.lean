import FullKRF.GroupConjugacy

/-! # Finitely many conjugacy classes for actions of a fixed finite group -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Conjugacy
set_option maxHeartbeats 850000

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]


/-- Labels identify actions up to simultaneous conjugation. -/
def FiniteActions (G : Type*) [Group G] : Prop :=
  ∀ (Γ : Type) [Group Γ] [Fintype Γ],
    ∃ n : ℕ, ∃ c : (Γ →* G) → Fin n,
      ∀ ρ σ, c ρ = c σ → ∃ a : G, ∀ i, ρ i * a = a * σ i

theorem Expansion.finite_actions (p : Expansion G V) : FiniteActions G := by
  classical
  intro Γ _ _
  obtain ⟨δ,hδ,h⟩ := p.local_conjugacy Γ
  obtain ⟨s,_,hs,hc⟩ := p.compact.finite_cover_balls (half_pos hδ)
  let : Fintype s := hs.fintype
  have he (a : G) : ∃ x : s, dist (p.D a) x.val < δ/2 := by
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hc (mem_range_self a))
    obtain ⟨hx,hd⟩ := mem_iUnion.mp hz
    exact ⟨⟨z,hx⟩,hd⟩
  choose f hf using he
  let e := Fintype.equivFin (Γ → s)
  refine ⟨_,fun ρ => e (fun i => f (ρ i)),fun ρ σ hρ => h ρ σ ?_⟩
  intro i
  have hi : f (ρ i) = f (σ i) := congrFun (e.injective hρ) i
  have hj := hf (ρ i)
  rw [hi] at hj
  rw [← dist_eq_norm]
  refine (dist_triangle_right _ _ (f (σ i)).val).trans ?_
  linarith only [hj,hf (σ i)]

theorem FiniteActions.prod {H : Type*} [Group H] (hg : FiniteActions G)
    (hh : FiniteActions H) : FiniteActions (G × H) := by
  intro Γ _ _
  obtain ⟨m,c,hc⟩ := hg Γ
  obtain ⟨n,d,hd⟩ := hh Γ
  let e := Fintype.equivFin (Fin m × Fin n)
  let f := MonoidHom.fst G H
  let g := MonoidHom.snd G H
  refine ⟨_,fun ρ => e (c (f.comp ρ),d (g.comp ρ)),fun ρ σ he => ?_⟩
  obtain ⟨a,ha⟩ := hc (f.comp ρ) (f.comp σ) (congrArg Prod.fst (e.injective he))
  obtain ⟨b,hb⟩ := hd (g.comp ρ) (g.comp σ) (congrArg Prod.snd (e.injective he))
  exact ⟨(a,b),fun i => Prod.ext (ha i) (hb i)⟩

end Conjugacy

end Paper
end AncientKRF
end
