import FullKRF.SimonsMetricDominates

/-! # A weak PIC₂ algebraic tensor with zero Ricci contraction vanishes -/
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

namespace Reaction
variable {ι : Type*} [Fintype ι] {e : OrthonormalBasis ι ℝ V}
    {S : Rigidity.Operator V} {c : ℝ}
open DifferentialGeometry.Geometry.Curvature Isotropic Isotropic.Pinching
local notation "Pairs" => Vec ι × Vec ι
theorem weak_real (hs : System H) (hr : Curvature H R) (hw : weak e R) (x y : V) :
    0 ≤ form R x y x y := by
  have hp : (frame e _ (alg hs hr)).PositiveCone := by
    apply of_ortho
    intro z w h
    rw [← score_sec hs hr]
    exact hw (z,w) h
  let v (x : V) : Vec ι := fun i => ⟨⟪e i,x⟫,0⟩
  have hv (x) : Isotropic.lift e (v x) = (x,0) := by
    simp [Isotropic.lift,v,e.sum_repr']
  have h := hp (v x) (v y)
  rw [← score_sec hs hr,twoWeight_score] at h
  simpa [hv,twoWeight,twoEval,form] using h

theorem weak_mixed_zero (hr : Curvature H R)
    (hp : ∀ x y, 0 ≤ form R x y x y) (hz : form R x y x y = 0) (z : V) :
    form R x y x z = 0 := by
  have hh (r : ℝ) :
      0 ≤ form R x z x z * (r*r) + 2 * form R x y x z * r + 0 := by
    have ha := hp x (y + r • z)
    simp only [form,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      hr.swap x z x y] at ha
    unfold form at hz ⊢
    linarith only [ha,hz]
  have hd := discrim_le_zero hh
  unfold discrim at hd
  apply sq_eq_zero_iff.mp
  linarith only [hd,sq_nonneg (form R x y x z)]

theorem flat (hs : System H) (hr : Curvature H R) (hw : weak e R)
    (hz : ric e R = 0) : R = 0 := by
  have hp := weak_real hs hr hw
  have hdiag (x y : V) : form R x y x y = 0 := by
    have hh : ∑ i, form R x (e i) x (e i) = 0 := by
      have he (i) : form R x (e i) x (e i) = ⟪R x (e i) (e i),x⟫ := by
        rw [form,hs.skew (hr.mem x _),neg_neg,real_inner_comm x]
      simp only [he,← sum_inner,← ric_apply,hz,LinearMap.zero_apply,inner_zero_left]
    have hl := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp x (e i))).mp hh
    have hy (i) : ⟪R x (e i) x,y⟫ = 0 :=
      neg_eq_zero.mp (weak_mixed_zero hr hp (hl i (Finset.mem_univ _)) y)
    have he (z : V) : ⟪R x z x,y⟫ = 0 := by
      rw [← e.sum_repr' z]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
        sum_inner,real_inner_smul_left,hy,mul_zero,Finset.sum_const_zero]
    exact neg_eq_zero.mpr (he y)
  ext x y z
  apply ext_inner_right ℝ
  intro w
  rw [LinearMap.zero_apply,LinearMap.zero_apply,LinearMap.zero_apply,inner_zero_left]
  exact neg_eq_zero.mp ((alg hs hr).zero_of_diag hdiag x y z w)

end Reaction

end AncientKRF.Paper.Simons
end
