import FullKRF.SimonsMetricDominates
import FullKRF.DualContact

/-! # Pulling weak PIC₂ back to the full space of operators -/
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

open Matrix Set Filter Topology TensorNorm
variable [FiniteDimensional ℝ V]

open DualSlice

def project (H : Submodule ℝ (Module.End ℝ V)) : 𝓡 →L[ℝ] 𝓡 :=
  let W := tensors H
  (W.subtype.comp ((LinearMap.id : W →ₗ[ℝ] W).exists_extend.choose)).toContinuousLinearMap

theorem project_curv (H : Submodule ℝ (Module.End ℝ V)) (R : 𝓡) :
    Curvature H (project H R) := by
  let W := tensors H
  exact ((LinearMap.id : W →ₗ[ℝ] W).exists_extend.choose R).property

theorem project_eq (hr : Curvature H R) : project H R = R := by
  let W := tensors H
  have h := (LinearMap.id : W →ₗ[ℝ] W).exists_extend.choose_spec
  exact congrArg Subtype.val (LinearMap.congr_fun h (⟨R,hr⟩ : W))

def tests (H : Submodule ℝ (Module.End ℝ V)) (e : OrthonormalBasis ι ℝ V) :
    Set (𝓡 →L[ℝ] ℝ) :=
  (fun p => (score e p).toContinuousLinearMap.comp (project H)) '' planes ι

theorem tests_iff : cone (tests H e) R ↔ weak e (project H R) := by
  refine ⟨fun h p hp => h _ ⟨p,hp,rfl⟩,fun h l hl => ?_⟩
  obtain ⟨p,hp,rfl⟩ := hl
  exact h p hp

theorem tests_curv (hr : Curvature H R) : cone (tests H e) R ↔ weak e R := by
  rw [tests_iff,project_eq hr]

theorem project_eval {p : 𝓡 →L[ℝ] ℝ} (hp : p ∈ base (tests H e) S) (T : 𝓡) :
    p (project H T) = p T := by
  have hh (Y : 𝓡) (hy : project H Y = 0) : 0 ≤ p Y := by
    apply hp.2
    rw [tests_iff,hy]
    exact fun _ _ => le_of_eq (map_zero _).symm
  have he := project_eq (project_curv H T)
  apply le_antisymm
  · exact sub_nonneg.mp (by rw [← map_sub]; exact hh _ (by rw [map_sub,he,sub_self]))
  exact sub_nonneg.mp (by rw [← map_sub]; exact hh _ (by rw [map_sub,he,sub_self]))

end Reaction

end AncientKRF.Paper.Simons
end
