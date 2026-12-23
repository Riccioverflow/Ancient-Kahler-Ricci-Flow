import FullKRF.AxisRestrict

/-! # Four parameters recover every curvature endomorphism from the rotations at a given unit vector -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
namespace AncientKRF.Paper.Isotropic
namespace ComplexStructure
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → V → V → V → ℝ} {P Q : Module.End ℝ V} {a b : V} {r : ℝ}

variable {u v : V × V} {D : LinearMap.BilinForm ℝ V}
    {R : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V}

/-- A positive curvature operator satisfying the infinitesimal row condition. -/
structure Action (D : LinearMap.BilinForm ℝ V) (T : V → V → V → V → ℝ)
    (R : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V) (u v : V × V) : Prop where
  prop : Positive T
  pos : ∀ x, x ≠ 0 → 0 < D x x
  sym : ∀ a b, D a b = D b a
  eq : ∀ a b z w, D z (R a b w) = T z w a b
  diag : ∀ x, R x x = 0
  row : Paired T u v
  tangent : ∀ a b, TangentRow T u v (R a b)
  inj : Function.Injective (realPart u v)

namespace Action
variable (h : Action D T R u v)
include h

theorem skew (a b z w : V) : D (R a b z) w = -D z (R a b w) := by
  rw [h.sym,h.eq,h.eq,h.prop.alg.anti_first]

theorem at_zero {x : V} (hx : x ≠ 0) {w : V} (hw : R x w x = 0) :
    ∃ s : ℝ, s • x = w := by
  apply h.prop.multiple hx
  rw [h.prop.alg.anti_last w x,← h.eq,hw,map_zero,neg_zero]

variable [FiniteDimensional ℝ V]

theorem determined (hd : Module.finrank ℝ V = 5) {a b c d : V}
    (he : entries D u v (R a b) = entries D u v (R c d)) : R a b = R c d := by
  apply sub_eq_zero.mp
  apply entries_inj h.prop h.inj h.pos h.sym hd
  · intro z w
    simp only [LinearMap.sub_apply,map_sub,h.skew]
    ring
  · intro p q
    have ht := h.tangent a b p q
    have ht' := h.tangent c d p q
    have ha := h.prop.alg
    simp only [LinearMap.sub_apply]
    simp only [sub_eq_add_neg,ha.add_left,ha.add_two,neg₁ ha,neg₂ ha]
    linarith only [ht,ht']
  · simp only [LinearMap.sub_apply,map_sub,h.eq,(h.row a b).1,(h.row c d).1]
  · simp only [LinearMap.sub_apply,map_sub,h.eq,(h.row a b).2,(h.row c d).2]
    ring
  rw [map_sub,he,sub_self]

theorem onto (hd : Module.finrank ℝ V = 5) {x : V} (hx : x ≠ 0) :
    Function.Surjective ((entries D u v).comp (R x)) := by
  let F := (entries D u v).comp (R x)
  have hm : Module.finrank ℝ (LinearMap.ker F) ≤ 1 := by
    rw [finrank_le_one_iff]
    refine ⟨⟨x,by rw [LinearMap.mem_ker,LinearMap.comp_apply,h.diag,map_zero]⟩,fun w => ?_⟩
    have hw := LinearMap.mem_ker.mp w.property
    have he : R x w = R x x := h.determined hd (by rw [h.diag,map_zero]; exact hw)
    obtain ⟨s,hs⟩ := h.at_zero hx (w := w) (by rw [he,h.diag,LinearMap.zero_apply])
    exact ⟨s,Subtype.ext hs⟩
  have hh := F.finrank_range_add_finrank_ker
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_iff_finrank_eq.mpr
  have he : Module.finrank ℝ Four = 4 := by simp [Four]
  have hl := (LinearMap.range F).finrank_le
  change Module.finrank ℝ (LinearMap.range F) = Module.finrank ℝ Four
  omega

end Action

end ComplexStructure
end AncientKRF.Paper.Isotropic
end
