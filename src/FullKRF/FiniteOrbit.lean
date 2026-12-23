import FullKRF.FiniteBase
import FullKRF.FiniteCharts

/-! # Orbifold balls and their stabilizers -/
noncomputable section
open Set Function
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Atlas
set_option maxHeartbeats 600000

variable {Γ V : Type*} [Group Γ] [NormedAddCommGroup V]
variable (ρ : Γ →* (V ≃ᵢ V)) {R r : ℝ}

def stabilizer (p : V) : Subgroup Γ where
  carrier := {a | ρ a p = p}
  one_mem' := by change ρ 1 p = p; rw [map_one]; rfl
  mul_mem' := by
    intro a b ha hb
    change ρ b p = p at hb
    change ρ (a*b) p = p
    rw [map_mul,IsometryEquiv.mul_apply,hb]
    exact ha
  inv_mem' := by
    intro a ha
    change ρ a p = p at ha
    change ρ a⁻¹ p = p
    apply (ρ a).injective
    rw [← IsometryEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one,ha]
    rfl

theorem stabilizer_ball {p z : V} (a : stabilizer ρ p) (h : z ∈ Metric.ball p r) :
    ρ a.val z ∈ Metric.ball p r := by
  rw [Metric.mem_ball] at h ⊢
  calc
    dist (ρ a.val z) p = dist (ρ a.val z) (ρ a.val p) := by rw [show ρ a.val p = p from a.property]
    _ = dist z p := (ρ a.val).dist_eq z p
    _ < r := h

variable [Finite Γ]

theorem dist_le (x y : V) : dist (pr ρ x) (pr ρ y) ≤ dist x y := d_dist ρ x y

theorem dist_min (x y : V) : ∃ a, dist (pr ρ x) (pr ρ y) = dist x (ρ a y) := d_eq ρ x y

theorem pr_lipschitz : LipschitzWith 1 (pr ρ) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using dist_le ρ x y

theorem pr_ball (p : V) (r : ℝ) :
    pr ρ '' Metric.ball p r = Metric.ball (pr ρ p) r := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (dist_le ρ y p).trans_lt hy
  intro hz
  obtain ⟨y,rfl⟩ := pr_surj ρ z
  rw [Metric.mem_ball,dist_comm] at hz
  obtain ⟨a,ha⟩ := dist_min ρ p y
  exact ⟨ρ a y,by rw [Metric.mem_ball,dist_comm,← ha]; exact hz,pr_act ρ a y⟩

theorem pr_open : IsOpenMap (pr ρ) := by
  intro S hS
  rw [Metric.isOpen_iff]
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hS y hy
  exact ⟨r,hr,by rw [← pr_ball]; exact image_mono hs⟩

variable {ρ}

/-- Only elements fixing p contribute to the distance on the expanded chart. -/
theorem Separated.distance {p x y : V} (h : Separated ρ p r)
    (hx : x ∈ Metric.ball p (100*r)) (hy : y ∈ Metric.ball p (100*r)) :
    ∃ a : stabilizer ρ p, dist (pr ρ x) (pr ρ y) = dist x (ρ a.val y) := by
  obtain ⟨a,ha⟩ := dist_min ρ x y
  have hm : dist x (ρ a y) ≤ dist x y := ha.symm.trans_le (dist_le ρ x y)
  have he : ρ a p = p := by
    by_contra hh
    have hd := h a hh
    unfold disp at hd
    rw [Metric.mem_ball] at hx hy
    have hu := dist_triangle (ρ a p) (ρ a y) p
    rw [(ρ a).dist_eq,dist_comm p y] at hu
    have hv := dist_triangle (ρ a y) x p
    rw [dist_comm (ρ a y) x] at hv
    have hw := dist_triangle x p y
    rw [dist_comm p y] at hw
    linarith [dist_nonneg (x := y) (y := p)]
  exact ⟨⟨a,he⟩,ha⟩

end Atlas

end Paper
end AncientKRF
end
