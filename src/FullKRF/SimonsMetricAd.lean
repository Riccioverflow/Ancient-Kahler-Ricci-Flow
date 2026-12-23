import FullKRF.SimonsZeroRicci
import FullKRF.SimonsExpansion

/-! # A nonnegative trace form for an algebra of skew maps -/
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

open LinearMap
variable {ι : Type*} [Fintype ι] {c : ℝ} {S : Rigidity.Operator V}

def System.adjointMap (h : System H) : H →ₗ[ℝ] Module.End ℝ H where
  toFun A := {
    toFun B := ⟨_,h.closed A.property B.property⟩
    map_add' := by
      intro X Y
      apply Subtype.ext
      change A.val * (X.val+Y.val) - (X.val+Y.val) * A.val =
        A.val*X.val - X.val*A.val + (A.val*Y.val - Y.val*A.val)
      rw [mul_add,add_mul,add_sub_add_comm]
    map_smul' := by
      intro r X
      apply Subtype.ext
      change A.val * (r • X.val) - (r • X.val) * A.val = r • (A.val*X.val - X.val*A.val)
      rw [mul_smul_comm,smul_mul_assoc,smul_sub] }
  map_add' := by
    intro X Y
    apply LinearMap.ext
    intro A
    apply Subtype.ext
    change (X.val+Y.val) * A.val - A.val * (X.val+Y.val) =
      X.val*A.val - A.val*X.val + (Y.val*A.val - A.val*Y.val)
    rw [mul_add,add_mul,add_sub_add_comm]
  map_smul' := by
    intro r X
    apply LinearMap.ext
    intro A
    apply Subtype.ext
    change (r • X.val) * A.val - A.val * (r • X.val) = r • (X.val*A.val - A.val*X.val)
    rw [mul_smul_comm,smul_mul_assoc,smul_sub]

def System.metric (h : System H) : LinearMap.BilinForm ℝ H :=
  pairing H - (((llcomp ℝ H H H).compr₂ (trace ℝ H)).compl₁₂ h.adjointMap h.adjointMap)

theorem System.metric_apply (h : System H) (X Y : H) :
    h.metric X Y = -trace ℝ V (X.val * Y.val) -
      trace ℝ H (h.adjointMap X * h.adjointMap Y) := rfl

theorem System.metric_symm (h : System H) (X Y : H) : h.metric X Y = h.metric Y X := by
  rw [h.metric_apply,h.metric_apply,trace_mul_comm ℝ X.val,trace_mul_comm ℝ (h.adjointMap X)]

theorem System.metric_nonneg [FiniteDimensional ℝ V] (h : System H) (X : H) :
    0 ≤ h.metric X X := by
  classical
  let e := stdOrthonormalBasis ℝ V
  have hp : ∀ v : V, v ≠ 0 → 0 < innerₗ V v v := fun _ hv => real_inner_self_pos.mpr hv
  have hb := orthonormal_iff_ite.mp e.orthonormal
  have ht := adjoint_nonpos (innerₗ V) H e.toBasis hb hp (fun Y => h.skew Y.property)
    (h.adjointMap X) (A := X.val) (fun _ => rfl)
  have hh := skew_trace (innerₗ V) ⟨fun _ _ => real_inner_comm _ _⟩ hp (A := X.val)
    (h.skew X.property)
  rw [h.metric_apply]
  exact sub_nonneg.mpr (ht.trans (neg_nonneg.mpr hh))

end AncientKRF.Paper.Simons
end
