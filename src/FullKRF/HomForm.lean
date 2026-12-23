import FullKRF.CurvatureStabilizer

/-! # Inner products on spaces of linear maps using an orthonormal basis -/
noncomputable section
namespace AncientKRF
namespace Paper
open LinearMap CurvatureTrace
namespace Rigidity

set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    {B : LinearMap.BilinForm ℝ V} {A D : Module.End ℝ V}
    {R T : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V}


variable {W : Type*} [AddCommGroup W] [Module ℝ W] (e : Module.Basis ι ℝ V)
    (C : LinearMap.BilinForm ℝ W)

def homForm : LinearMap.BilinForm ℝ (V →ₗ[ℝ] W) :=
  LinearMap.mk₂ ℝ (fun L M => ∑ i, C (L (e i)) (M (e i)))
    (by intros; simp only [LinearMap.add_apply,map_add,Finset.sum_add_distrib])
    (by intros; simp only [LinearMap.smul_apply,map_smul,Finset.smul_sum])
    (by intros; simp only [LinearMap.add_apply,map_add,Finset.sum_add_distrib])
    (by intros; simp only [LinearMap.smul_apply,map_smul,Finset.smul_sum])

theorem homForm_apply (L M : V →ₗ[ℝ] W) :
    homForm e C L M = ∑ i, C (L (e i)) (M (e i)) := rfl

theorem homForm_symm (h : C.IsSymm) : (homForm e C).IsSymm := by
  constructor
  intro L M
  exact Finset.sum_congr rfl fun i _ => h.eq _ _

theorem homForm_pos (h : ∀ w, w ≠ 0 → 0 < C w w) (L : V →ₗ[ℝ] W) (hn : L ≠ 0) :
    0 < homForm e C L L := by
  have hn' : ∃ i, L (e i) ≠ 0 := by
    by_contra! he
    exact hn (e.ext (fun i => he i))
  obtain ⟨i,hi⟩ := hn'
  rw [homForm_apply]
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i,Finset.mem_univ _,h _ hi⟩
  by_cases hj : L (e j) = 0
  · simp [hj]
  exact (h _ hj).le

end Rigidity

end Paper
end AncientKRF
end
