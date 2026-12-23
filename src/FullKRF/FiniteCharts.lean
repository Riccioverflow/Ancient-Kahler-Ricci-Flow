import FullKRF.FiniteMean

/-! # Countably many uniformly sized Euclidean balls with disjoint large translates -/
noncomputable section
open Set Function
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Atlas
set_option maxHeartbeats 600000

variable {Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (ρ : Γ →* (V ≃ᵢ V)) {R r : ℝ}

/-- A translate of the 100-fold ball meets it only for elements
fixing the center. The extra clearance also gives a quotient distance
formula on the expanded ball. -/
def Separated (p : V) (r : ℝ) : Prop :=
  ∀ a, ρ a p ≠ p → 500*r ≤ disp ρ p a

variable {ρ}
omit [NormedSpace ℝ V] in
theorem Separated.intersect {p y : V} (h : Separated ρ p r) {a : Γ}
    (hy : y ∈ Metric.ball p (100*r)) (ha : ρ a y ∈ Metric.ball p (100*r)) :
    ρ a p = p := by
  by_contra hh
  have hd := h a hh
  unfold disp at hd
  have h₁ := dist_triangle (ρ a p) (ρ a y) p
  rw [(ρ a).dist_eq,dist_comm p y] at h₁
  rw [Metric.mem_ball] at hy ha
  linarith [dist_nonneg (x := y) (y := p)]

variable (ρ)
theorem around [Finite Γ] (x : V) {k : ℕ} (hk : Nat.card Γ ≤ k) (hR : 0 < R) :
    ∃ p r, lower k * R ≤ r ∧ r ≤ R ∧ x ∈ Metric.ball p r ∧ Separated ρ p r := by
  let : Fintype Γ := Fintype.ofFinite Γ
  obtain ⟨r,hl,hu,hg⟩ := gap (disp ρ x) k hR Finset.univ
    (by rwa [Finset.card_univ,← Nat.card_eq_fintype_card])
  have hr : 0 < r := (mul_pos (lower_pos k) hR).trans_le hl
  have hh (a) := hg a (Finset.mem_univ _)
  let H := nearby ρ x hr hh
  let : Fintype H := Fintype.ofFinite H
  let σ := ρ.comp H.subtype
  let p := mean σ x
  have hp : dist p x ≤ r/2 := mean_dist σ x (fun a => a.property)
  refine ⟨p,r,hl,hu,?_,?_⟩
  · rw [Metric.mem_ball,dist_comm]
    linarith
  intro a ha
  have hn : 800*r ≤ disp ρ x a := by
    by_contra! he
    exact ha (mean_fixed σ x ⟨a,hh a he⟩)
  have h₁ := dist_triangle (ρ a x) (ρ a p) x
  rw [(ρ a).dist_eq,dist_comm x p] at h₁
  unfold disp at *
  linarith [dist_triangle (ρ a p) p x]

theorem countable_cover [Finite Γ] [SecondCountableTopology V] {k : ℕ}
    (hk : Nat.card Γ ≤ k) (hR : 0 < R) :
    ∃ (p : ℕ → V) (r : ℕ → ℝ),
      (∀ i, lower k * R ≤ r i ∧ r i ≤ R ∧ Separated ρ (p i) (r i)) ∧
      ∀ x : V, ∃ i, x ∈ Metric.ball (p i) (r i) := by
  choose p r hl hu hx hs using fun x : V => around ρ x hk hR
  let U := fun x => Metric.ball (p x) (r x)
  obtain ⟨S,hS,he⟩ := TopologicalSpace.isOpen_iUnion_countable U
    (fun _ => Metric.isOpen_ball)
  have hc (x : V) : ∃ y ∈ S, x ∈ U y := by
    have hz : x ∈ ⋃ i ∈ S, U i := by rw [he]; exact mem_iUnion.mpr ⟨x,hx x⟩
    simpa only [mem_iUnion,exists_prop] using hz
  obtain ⟨z,hz,_⟩ := hc 0
  obtain ⟨f,hf⟩ := hS.exists_eq_range ⟨z,hz⟩
  refine ⟨p ∘ f,r ∘ f,fun i => ⟨hl _,hu _,hs _⟩,?_⟩
  intro x
  obtain ⟨y,hy,hm⟩ := hc x
  rw [hf] at hy
  obtain ⟨i,rfl⟩ := hy
  exact ⟨i,hm⟩

end Atlas

end Paper
end AncientKRF
end
