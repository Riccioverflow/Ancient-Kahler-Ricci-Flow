import FullKRF.EinsteinBack

/-! # Invariance of the tensor inner product under an orthogonal change of frame -/
noncomputable section
namespace AncientKRF
namespace Paper
open CurvatureTrace Rigidity
set_option maxHeartbeats 630000
variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*} [Fintype ι]
namespace Einstein


variable {B : LinearMap.BilinForm ℝ V} [DecidableEq ι]
    (e : Module.Basis ι ℝ V) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hb : B.IsSymm)

include he in
theorem expand (v : V) : ∑ i, B (e i) v • e i = v := by
  have ht (i) : B (e i) v = e.repr v i := by
    rw [proj B e (fun i j h => by rw [he,ite_eq_right h]),he,ite_eq_left rfl,mul_one]
  simp only [ht,e.sum_repr]

include he hb
theorem hom_invariant (f : Module.Basis ι ℝ V)
    (hf : ∀ i j, B (f i) (f j) = if i = j then 1 else 0)
    (C : LinearMap.BilinForm ℝ W) : homForm e C = homForm f C := by
  apply LinearMap.ext
  intro L
  apply LinearMap.ext
  intro N
  have hh (i) : C (L (e i)) (N (e i)) =
      ∑ j, C (L (f j)) (N (B (e i) (f j) • e i)) := by
    have hL := congrArg L (expand f hf (e i))
    rw [← hL,map_sum,map_sum,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul,map_smul,LinearMap.smul_apply,map_smul,map_smul,show B (f j) (e i) = B (e i) (f j) from hb.eq _ _]
  rw [homForm_apply,homForm_apply]
  simp_rw [hh]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [← map_sum,← map_sum,expand e he]

theorem pairing_back (A : V ≃ₗ[ℝ] V) (hA : ∀ x y, B (A x) (A y) = B x y)
    (R T : Operator V) :
    innerForm e B (back A R) (back A T) = innerForm e B R T := by
  let f := e.map A
  have hf (i j) : B (f i) (f j) = if i = j then 1 else 0 :=
    (hA _ _).trans (he _ _)
  have hA' (x y) : B (A.symm x) (A.symm y) = B x y := by
    rw [← hA,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  have he' : innerForm e B = innerForm f B := by
    unfold innerForm
    rw [hom_invariant e he hb f hf,hom_invariant e he hb f hf,hom_invariant e he hb f hf]
  conv_rhs => rw [he']
  simp only [innerForm,homForm_apply,back_apply,hA']
  rfl

end Einstein

end Paper
end AncientKRF
end
