import FullKRF.FiniteGap

/-! # The metric quotient of a finite Euclidean isometry group -/
noncomputable section
open Set Function
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Atlas
set_option maxHeartbeats 600000

variable {Γ V : Type*} [Group Γ] [NormedAddCommGroup V]
variable (ρ : Γ →* (V ≃ᵢ V)) {R r : ℝ}

def orbitSetoid : Setoid V where
  r x y := ∃ a, ρ a y = x
  iseqv := by
    refine ⟨fun x => ⟨1,by rw [map_one]; rfl⟩,?_,?_⟩
    · rintro x y ⟨a,rfl⟩
      exact ⟨a⁻¹,by rw [← IsometryEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl⟩
    rintro x y z ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a*b,by rw [map_mul,IsometryEquiv.mul_apply]⟩

def Base := Quotient (orbitSetoid ρ)

def pr : V → Base ρ := Quotient.mk (orbitSetoid ρ)

theorem pr_surj : Surjective (pr ρ) := Quotient.mk_surjective

theorem pr_eq {x y : V} : pr ρ x = pr ρ y ↔ ∃ a, ρ a y = x :=
  ⟨Quotient.exact,@Quotient.sound V (orbitSetoid ρ) x y⟩

theorem pr_act (a : Γ) (x : V) : pr ρ (ρ a x) = pr ρ x := (pr_eq ρ).mpr ⟨a,rfl⟩

variable [Finite Γ]

theorem min_exists (x y : V) : ∃ a, ∀ b, dist x (ρ a y) ≤ dist x (ρ b y) := by
  obtain ⟨a,_,h⟩ := Set.exists_min_image Set.univ (fun b => dist x (ρ b y))
    Set.finite_univ Set.univ_nonempty
  exact ⟨a,fun b => h b (mem_univ _)⟩

def d (x y : V) : ℝ := dist x (ρ (min_exists ρ x y).choose y)

theorem d_le (x y : V) (a : Γ) : d ρ x y ≤ dist x (ρ a y) :=
  (min_exists ρ x y).choose_spec a

theorem d_eq (x y : V) : ∃ a, d ρ x y = dist x (ρ a y) := ⟨_,rfl⟩

theorem d_dist (x y : V) : d ρ x y ≤ dist x y := by
  have h := d_le ρ x y 1
  rw [map_one] at h
  exact h

theorem d_flip (x y : V) : d ρ y x ≤ d ρ x y := by
  obtain ⟨a,he⟩ := d_eq ρ x y
  refine (d_le ρ y x a⁻¹).trans_eq ?_
  rw [he,← (ρ a).dist_eq y (ρ a⁻¹ x),← IsometryEquiv.mul_apply,← map_mul,
    mul_inv_cancel,map_one]
  exact dist_comm _ _

theorem d_comm (x y : V) : d ρ x y = d ρ y x := le_antisymm (d_flip ρ y x) (d_flip ρ x y)

theorem d_triangle (x y z : V) : d ρ x z ≤ d ρ x y + d ρ y z := by
  obtain ⟨a,ha⟩ := d_eq ρ x y
  obtain ⟨b,hb⟩ := d_eq ρ y z
  refine (d_le ρ x z (a*b)).trans ?_
  rw [ha,hb,map_mul,IsometryEquiv.mul_apply]
  exact (dist_triangle _ (ρ a y) _).trans_eq (by rw [(ρ a).dist_eq])

theorem d_zero (x y : V) : d ρ x y = 0 ↔ pr ρ x = pr ρ y := by
  rw [pr_eq]
  obtain ⟨a,ha⟩ := d_eq ρ x y
  constructor
  · intro h
    exact ⟨a,(dist_eq_zero.mp (ha.symm.trans h)).symm⟩
  rintro ⟨b,rfl⟩
  exact le_antisymm ((d_le ρ _ _ b).trans_eq (dist_self _)) (ha.symm ▸ dist_nonneg)

theorem d_congr (x x' y y' : V) (hx : pr ρ x = pr ρ x') (hy : pr ρ y = pr ρ y') :
    d ρ x y = d ρ x' y' := by
  have h₁ := (d_zero ρ _ _).mpr hx
  have h₂ := (d_zero ρ _ _).mpr hy
  have h₃ := (d_zero ρ _ _).mpr hx.symm
  have h₄ := (d_zero ρ _ _).mpr hy.symm
  linarith only [h₁,h₂,h₃,h₄,d_triangle ρ x x' y,d_triangle ρ x' y' y,
    d_triangle ρ x' x y',d_triangle ρ x y y']

def quotientDist : Base ρ → Base ρ → ℝ :=
  Quotient.lift₂ (s₁ := orbitSetoid ρ) (s₂ := orbitSetoid ρ) (d ρ)
    fun x y x' y' hx hy => d_congr ρ x x' y y' (Quotient.sound hx) (Quotient.sound hy)

instance baseMetric : MetricSpace (Base ρ) where
  dist := quotientDist ρ
  dist_self x := by
    obtain ⟨y,rfl⟩ := pr_surj ρ x
    exact (d_zero ρ y y).mpr rfl
  dist_comm x y := by
    obtain ⟨a,rfl⟩ := pr_surj ρ x
    obtain ⟨b,rfl⟩ := pr_surj ρ y
    exact d_comm ρ a b
  dist_triangle x y z := by
    obtain ⟨a,rfl⟩ := pr_surj ρ x
    obtain ⟨b,rfl⟩ := pr_surj ρ y
    obtain ⟨c,rfl⟩ := pr_surj ρ z
    exact d_triangle ρ a b c
  eq_of_dist_eq_zero := by
    intro x y h
    obtain ⟨a,rfl⟩ := pr_surj ρ x
    obtain ⟨b,rfl⟩ := pr_surj ρ y
    exact (d_zero ρ a b).mp h

end Atlas

end Paper
end AncientKRF
end
