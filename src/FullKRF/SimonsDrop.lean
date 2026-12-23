import FullKRF.SimonsJacobi
import FullKRF.SimonsRadical
import FullKRF.SimonsKernel

/-! # Two strict reductions of a stable family from one flat plane -/
noncomputable section
namespace AncientKRF.Paper.Simons
open Rigidity CurvatureTrace
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "EndV" => Module.End ℝ V
local notation "𝓡" => Rigidity.Operator V
variable {H : Submodule ℝ (Module.End ℝ V)}
    {R T : Rigidity.Operator V} {A B : Module.End ℝ V} {x y z w : V}
    {U : Submodule ℝ (Rigidity.Operator V)} {E : Submodule ℝ V}


theorem System.normal_sub (hs : System H) (hy : y ∈ normal H x) (c : ℝ) :
    x ∈ normal H (y-c • x) :=
  hs.symm ((normal H x).sub_mem hy ((normal H x).smul_mem c (hs.self x)))

theorem Curvature.eigen_normal (h : Curvature H R) (hs : System H)
    (hy : y ∈ normal H x) {r s : ℝ}
    (hr : jac R x x w = r • w) (hs' : jac R x y w = s • w)
    (ho : jac R x x w ≠ 0) : w ∈ normal H (y-(s/r) • x) := by
  have hn : r ≠ 0 := fun he => ho (by rw [hr,he,zero_smul])
  apply mem_normal.mpr
  intro A ha
  have he := congrArg (fun v => ⟪v,w⟫) (h.linear hs hy ha)
  change ⟪jac R x x (A y),w⟫ = ⟪jac R x y (A x),w⟫ at he
  rw [h.symmetric (hs.self x) (A y),h.symmetric hy (A x),hr,hs',real_inner_smul_right,
    real_inner_smul_right] at he
  rw [map_sub,map_smul,inner_sub_left,real_inner_smul_left]
  field_simp
  linarith only [he]

variable [FiniteDimensional ℝ V]

theorem Family.drop (h : Family H U) (hs : System H) (hi : Irreducible H)
    (hne : U ≠ ⊥) (hx : x ≠ 0) (hy : y ∈ normal H x) :
    ∃ c : ℝ, kernelOn U (normal H (y-c • x)) < U := by
  obtain ⟨R,hr,v,hv⟩ := h.jacobi_nonzero hi hne hx
  have hh := h.good hr
  obtain ⟨w,r,s,h₁,h₂,h₃⟩ := joint_vector (hh.symmetric (hs.self x)) (hh.symmetric hy)
    (hh.commute hs hy) (x := v) hv
  have hw := hh.eigen_normal hs hy h₁ h₂ h₃
  have hz := hs.normal_sub hy (s/r)
  exact ⟨s/r,kernelOn_lt hr (fun he => h₃ (he hz hw hz))⟩

theorem Family.two_drops (h : Family H U) (hs : System H) (hi : Irreducible H)
    (hne : U ≠ ⊥) (hn : Nontransitive H) :
    ∃ x z : V, ∃ d : ℝ, x ≠ 0 ∧ x ∈ normal H z ∧ x ∈ normal H (x-d • z) ∧
      kernelOn U (normal H z) < U ∧ kernelOn U (normal H (x-d • z)) < U := by
  obtain ⟨x,y,hx,hy,hxy,hny⟩ := hn
  obtain ⟨c,hc⟩ := h.drop hs hi hne hx hny
  let z := y - c • x
  have hz : z ≠ 0 := by
    intro he
    have he' : y = c • x := sub_eq_zero.mp he
    have hh : ⟪y,y⟫ = 0 := by
      calc
        _ = ⟪c • x,y⟫ := congrArg (fun v => ⟪v,y⟫) he'
        _ = 0 := by rw [real_inner_smul_left,hxy,mul_zero]
    exact hy (inner_self_eq_zero.mp hh)
  have ha : x ∈ normal H z := hs.normal_sub hny c
  obtain ⟨d,hd⟩ := h.drop hs hi hne hz ha
  exact ⟨x,z,d,hx,ha,hs.symm ((normal H x).sub_mem (hs.self x)
    ((normal H x).smul_mem d (hs.symm ha))),hc,hd⟩


end AncientKRF.Paper.Simons
end
