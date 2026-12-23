import FullKRF.MotionProbe

/-! # Local conjugacy for isometry groups with a separating invariant kernel -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Conjugacy
set_option maxHeartbeats 850000

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Motion
open Metric
variable {X : Type*} [MetricSpace X] [CompactSpace X]
local notation "Iso" => X ≃ᵢ X
local notation "Probe" => C(X × X, ℝ)


def changeVariables (f : X × X → X × X) (hc : Continuous f)
    (hs : Function.Surjective f) : (Probe) →ₗᵢ[ℝ] (Probe) where
  toFun u := u.comp ⟨f,hc⟩
  map_add' := by intro u v; rfl
  map_smul' := by intro r u; rfl
  norm_map' := by
    intro u
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => u.norm_coe_le_norm (f x)
    · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro y
      obtain ⟨x,rfl⟩ := hs y
      exact (u.comp (⟨f,hc⟩ : C(X × X,X × X))).norm_coe_le_norm x

namespace Kernel
variable (k : Kernel X)

omit [CompactSpace X] in
theorem inverse (g : Iso) (x y : X) : k.K (g x) y = k.K x (g.symm y) := by
  simpa using k.invariant g x (g.symm y)

theorem error : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ g h : Iso, ‖k.offset h‖ ≤ r →
    ‖k.offset (g*h) - (k.offset g + k.offset h)‖ ≤ ε * ‖k.offset g‖ := by
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := k.mixed (ε/k.C) (div_pos hε k.pos)
  refine ⟨δ/k.C,div_pos hδ k.pos,fun g h hh => ?_⟩
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  rintro ⟨x,y⟩
  have h₁ : dist (h x) x ≤ δ := (k.motion h x).trans (by rw [mul_comm]; exact (le_div_iff₀ k.pos).mp hh)
  have h₂ : dist (g.symm y) y ≤ k.C * ‖k.offset g‖ := by
    rw [← g.dist_eq,g.apply_symm_apply,dist_comm]
    exact k.motion g y
  have he' := he (h x) x y (g.symm y) h₁
  change ‖(k.K (g (h x)) y - k.K x y) -
    ((k.K (g x) y - k.K x y) + (k.K (h x) y - k.K x y))‖ ≤ _
  rw [Real.norm_eq_abs,k.inverse g,k.inverse g]
  refine le_trans (le_of_eq ?_) (he'.trans ((mul_le_mul_of_nonneg_left h₂
      (div_nonneg hε.le k.pos.le)).trans_eq (by field_simp [k.pos.ne'])))
  congr 1
  ring

def expansion : Expansion (Iso) (Probe) where
  D := k.offset
  one := by ext ⟨x,y⟩; exact sub_self _
  faithful := k.faithful
  compact := k.compact
  left := by
    intro a
    let f := fun p : X × X => (p.1,a.symm p.2)
    have hc : Continuous f := continuous_fst.prodMk (a.symm.continuous.comp continuous_snd)
    have hs : Function.Surjective f := fun p => ⟨(p.1,a p.2),by simp [f]⟩
    refine ⟨changeVariables f hc hs,fun g => ?_⟩
    ext ⟨x,y⟩
    change k.K (a (g x)) y - k.K x y =
      (k.K (a x) y - k.K x y) + (k.K (g x) (a.symm y) - k.K x (a.symm y))
    rw [k.inverse a,k.inverse a]
    ring
  right := by
    intro b
    let f := fun p : X × X => (b p.1,p.2)
    have hc : Continuous f := (b.continuous.comp continuous_fst).prodMk continuous_snd
    have hs : Function.Surjective f := fun p => ⟨(b.symm p.1,p.2),by simp [f]⟩
    refine ⟨changeVariables f hc hs,fun g => ?_⟩
    ext ⟨x,y⟩
    change k.K (g (b x)) y - k.K x y =
      (k.K (b x) y - k.K x y) + (k.K (g (b x)) y - k.K (b x) y)
    ring
  error := k.error

end Kernel
end Motion

end Conjugacy

end Paper
end AncientKRF
end
