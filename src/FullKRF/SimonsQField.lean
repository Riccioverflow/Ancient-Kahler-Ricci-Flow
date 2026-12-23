import FullKRF.SimonsQTests
import FullKRF.SimonsQContact

/-! # Inward pointing of the normalized Einstein reaction on the projected cone -/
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

def field (e : OrthonormalBasis ι ℝ V) (H : Submodule ℝ (Module.End ℝ V)) (c : ℝ) (T : 𝓡) :=
  Q e (project H T) - (2*c) • project H T

theorem field_eq (hr : Curvature H R) (e : OrthonormalBasis ι ℝ V) (c : ℝ) :
    field e H c R = Q e R - (2*c) • R := by rw [field,project_eq hr]

theorem field_smooth (e : OrthonormalBasis ι ℝ V) (H : Submodule ℝ (Module.End ℝ V)) (c : ℝ) :
    ContDiff ℝ 1 (field e H c) :=
  ((smooth_Q e).comp (project H).contDiff).sub (show ContDiff ℝ 1 (fun x => (2*c) • project H x) by fun_prop)

variable [DecidableEq ι]

theorem field_inward (hs : System H) (e : OrthonormalBasis ι ℝ V) (S : 𝓡) (c : ℝ) :
    Inward (tests H e) S (field e H c) := by
  intro T ht p hp hz
  have he : p (project H T) = 0 := (project_eval hp T).trans hz
  have hh := tangent hs (project_curv H T) (tests_iff.mp ht) p.toLinearMap
    (fun Y hy h => hp.2 Y ((tests_curv hy).mpr h)) he
  rw [field,map_sub,map_smul,smul_eq_mul,he,mul_zero,sub_zero]
  exact hh

omit [DecidableEq ι] in
theorem unitPoint (hs : System (CurvatureTrace.span S)) (hr : Curvature (CurvatureTrace.span S) S)
    (hi : Invariant S) (he : ric e S = c • (1 : EndV)) (hc : 0 < c)
    (hw : weak e S) : UnitPoint (tests (CurvatureTrace.span S) e) S := by
  refine ⟨(tests_curv hr).mpr hw,fun T => ?_⟩
  obtain ⟨C,hC⟩ := dominates_score hs hr hi he hc (project_curv (CurvatureTrace.span S) T)
  refine ⟨C,tests_iff.mpr ?_⟩
  rwa [map_sub,map_smul,project_eq hr]

end Reaction

end AncientKRF.Paper.Simons
end
