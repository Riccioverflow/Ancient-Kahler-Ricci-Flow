import FullKRF.AxisRank
import FullKRF.AxisOdd

/-! # No positive five-dimensional curvature action preserving a complex null plane -/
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

theorem Action.not_five [FiniteDimensional ℝ V] (h : Action D T R u v)
    {d : ℕ} (e : Module.Basis (Fin d) ℝ V)
    (he : ∀ i j, D (e i) (e j) = if i = j then 1 else 0)
    (hd : Module.finrank ℝ V = 5) : False := by
  have ho : Odd d := by
    have hh := Module.finrank_eq_card_basis e
    rw [Fintype.card_fin] at hh
    rw [← hh,hd]
    exact ⟨2,rfl⟩
  have hz (a b : V) : R a b = 0 := by
    obtain ⟨x,hx,hx'⟩ := skew_kernel e he (h.skew a b) h.sym ho
    obtain ⟨w,hw⟩ := h.onto hd hx' (entries D u v (R a b))
    have ha := h.determined hd (a := x) (b := w) (c := a) (d := b) hw
    rw [← ha] at hx ⊢
    obtain ⟨s,hs⟩ := h.at_zero hx' hx
    rw [← hs,map_smul,h.diag,smul_zero]
  have hs : Module.finrank ℝ (⊤ : Submodule ℝ V) ≤ 1 := by
    apply h.prop.small
    intro a _ b _
    rw [← h.eq,hz,LinearMap.zero_apply,map_zero]
  rw [finrank_top,hd] at hs
  omega

end ComplexStructure
end AncientKRF.Paper.Isotropic
end
