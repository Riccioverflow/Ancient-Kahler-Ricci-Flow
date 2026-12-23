import FullKRF.SimonsQUnit

/-! # Linear recovery of a curvature operator and its dual evaluations from four-frame entries -/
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

def entries (e : OrthonormalBasis ι ℝ V) : 𝓡 →ₗ[ℝ] ((Fin 4 → ι) → ℝ) where
  toFun T i := ⟪T (e (i 0)) (e (i 1)) (e (i 2)),e (i 3)⟫
  map_add' R T := by funext; simp only [LinearMap.add_apply,inner_add_left,Pi.add_apply]
  map_smul' a R := by
    funext
    simp only [LinearMap.smul_apply,real_inner_smul_left,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]

theorem entries_injective (e : OrthonormalBasis ι ℝ V) : Function.Injective (entries e) := by
  intro R T he
  apply e.toBasis.ext
  intro i
  apply e.toBasis.ext
  intro j
  apply e.toBasis.ext
  intro k
  apply ext_inner_right ℝ
  intro w
  rw [← e.sum_repr' w]
  simp only [_root_.inner_sum,real_inner_smul_right]
  exact Finset.sum_congr rfl fun l _ => congrArg (⟪e l,w⟫ * ·) (congrFun he ![i,j,k,l])

theorem recover (e : OrthonormalBasis ι ℝ V) (R : 𝓡) :
    (entries e).leftInverse (entries e R) = R :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (entries_injective e)) _

theorem coefficients (e : OrthonormalBasis ι ℝ V) (p : 𝓡 →ₗ[ℝ] ℝ) :
    ∃ a : (Fin 4 → ι) → ℝ, ∀ T : 𝓡, p T = ∑ i, a i * entries e T i := by
  classical
  let B := Pi.basisFun ℝ (Fin 4 → ι)
  let q := p.comp (entries e).leftInverse
  refine ⟨fun i => q (B i),fun T => ?_⟩
  have hh := congrArg q (B.sum_repr (entries e T))
  have he : q (entries e T) = p T := congrArg p (recover e T)
  rw [he,map_sum] at hh
  refine hh.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul,smul_eq_mul,mul_comm]
  simp [B]

end Reaction

end AncientKRF.Paper.Simons
end
