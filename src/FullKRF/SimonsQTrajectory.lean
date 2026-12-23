import FullKRF.SimonsQCross
import FullKRF.TensorTopology
import FullKRF.ConeNormal
import Mathlib.Analysis.ODE.ExistUnique

/-! # Local reaction trajectories in an invariant subspace -/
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

open Matrix Set Filter Topology TensorNorm
variable [FiniteDimensional ℝ V]

theorem smooth_Q (e : OrthonormalBasis ι ℝ V) : ContDiff ℝ 1 (Q e) := by
  let L : (𝓡 →ₗ[ℝ] 𝓡) →ₗ[ℝ] (𝓡 →L[ℝ] 𝓡) := LinearMap.toContinuousLinearMap.toLinearMap
  let B := (L.comp (bilinear e)).toContinuousLinearMap
  change ContDiff ℝ 1 (fun x => B x x)
  exact B.contDiff.clm_apply contDiff_id

/-- The pointwise reaction admits local trajectories entirely in the
space of algebraic curvature tensors with image in the fixed Lie algebra. -/
theorem trajectory (hs : System H) (hr : Curvature H R) (e : OrthonormalBasis ι ℝ V) :
    ∃ u : ℝ → 𝓡, u 0 = R ∧ (∀ t, Curvature H (u t)) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt u (Q e (u t)) t := by
  let W := tensors H
  let : CompleteSpace W := FiniteDimensional.completeSpace ℝ _
  obtain ⟨P,hP⟩ := (LinearMap.id : W →ₗ[ℝ] W).exists_extend
  let I : W →L[ℝ] 𝓡 := W.subtypeL
  let F (x : W) := P (Q e (I x))
  have hf : ContDiff ℝ 1 F :=
    P.toContinuousLinearMap.contDiff.comp ((smooth_Q e).comp I.contDiff)
  let a : W := ⟨R,hr⟩
  obtain ⟨α,ha,ε,hε,h⟩ :=
    (hf.contDiffAt (x := a)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  refine ⟨fun t => I (α t),by exact congrArg I ha,fun t => (α t).property,?_⟩
  filter_upwards [Ioo_mem_nhds (sub_lt_self 0 hε) (lt_add_of_pos_right 0 hε)] with t ht
  have hh := I.hasFDerivAt.comp_hasDerivAt t (h t ht)
  have hm : Q e (I (α t)) ∈ W := curvature hs (α t).property e
  have he : I (F (α t)) = Q e (I (α t)) :=
    congrArg Subtype.val (LinearMap.congr_fun hP (⟨_,hm⟩ : W))
  rw [he] at hh
  exact hh

end Reaction

end AncientKRF.Paper.Simons
end
