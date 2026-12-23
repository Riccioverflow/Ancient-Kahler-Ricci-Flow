import FullKRF.SimonsQCompact

/-! # Uniform frame bounds near an algebraic curvature tensor -/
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

theorem bound_frames [DecidableEq ι] (e : OrthonormalBasis ι ℝ V) (R : 𝓡) :
    ∃ L : ℝ, ∀ T ∈ Metric.closedBall R 1, ∀ (h : IsAlgCurvForm (form T)),
      (frame e _ h).Bound L := by
  let : ProperSpace (𝓡) := FiniteDimensional.proper ℝ _
  let f (p : 𝓡 × Vec ι × Vec ι × Vec ι × Vec ι) :=
    extendCurvature (form p.1)
      (Isotropic.lift e p.2.1) (Isotropic.lift e p.2.2.1)
      (Isotropic.lift e p.2.2.2.1) (Isotropic.lift e p.2.2.2.2)
  have hf : Continuous f :=
    complex_cont continuous_fst (lift_cont e continuous_snd.fst)
      (lift_cont e continuous_snd.snd.fst) (lift_cont e continuous_snd.snd.snd.fst)
      (lift_cont e continuous_snd.snd.snd.snd)
  have hu := compact_unit ι
  have hk := (isCompact_closedBall R 1).prod (hu.prod (hu.prod (hu.prod hu)))
  obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨L,fun T hT _ z w hz hw i j => ?_⟩
  exact hL (T,star z,unit i,w,unit j) ⟨hT,(mass_star z).trans hz,mass_unit i,hw,mass_unit j⟩

theorem score_bound (e : OrthonormalBasis ι ℝ V) (hr : ∀ p ∈ planes ι, 0 ≤ score e p R) :
    ∀ᶠ T in 𝓝 R, ∀ p ∈ planes ι, -1 ≤ score e p T := by
  refine (compact_planes ι).eventually_forall_of_forall_eventually
    (P := fun T p => -1 ≤ score e p T) ?_
  intro p hp
  have h : ContinuousAt (fun z : 𝓡 × Pairs => score e z.2 z.1) (R,p) :=
    (score_cont e continuous_fst continuous_snd).continuousAt
  have hl : (-1 : ℝ) < score e p R := neg_one_lt_zero.trans_le (hr p hp)
  exact h.eventually (le_mem_nhds hl)

end Reaction

end AncientKRF.Paper.Simons
end
