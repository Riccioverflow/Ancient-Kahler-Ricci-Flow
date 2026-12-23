import FullKRF.SimonsQScore
import FullKRF.TensorTopology

/-! # Compact tests and continuous complex evaluations in the space of curvature operators -/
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

def planes (ι : Type*) [Fintype ι] : Set (Vec ι × Vec ι) := {p | Ortho p.1 p.2}

theorem compact_unit (ι : Type*) [Fintype ι] : IsCompact {z : Vec ι | mass z = 1} := by
  have h : Continuous (mass (ι := ι)) := by unfold mass dotProduct; fun_prop
  refine (isCompact_closedBall (0 : Vec ι) 1).of_isClosed_subset
    (isClosed_eq h continuous_const) ?_
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (entry_le hz)

theorem compact_planes (ι : Type*) [Fintype ι] : IsCompact (planes ι) := by
  have h : Continuous (fun p : Vec ι × Vec ι => star p.1 ⬝ᵥ p.2) := by
    unfold dotProduct
    fun_prop
  have he : planes ι =
      ({z : Vec ι | mass z = 1} ×ˢ {z : Vec ι | mass z = 1}) ∩
      {p | star p.1 ⬝ᵥ p.2 = 0} := by
    ext p
    exact ⟨fun h => ⟨⟨h.first,h.second⟩,h.perp⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [he]
  exact ((compact_unit ι).prod (compact_unit ι)).inter_right (isClosed_eq h continuous_const)

section
variable {X : Type*} [TopologicalSpace X] {B : X → Rigidity.Operator V}
    {a b d f : X → V} {u v p q : X → V × V}

theorem form_cont (hb : Continuous B) (ha : Continuous a) (hc : Continuous b)
    (hd : Continuous d) (hf : Continuous f) :
    Continuous (fun x => form (B x) (a x) (b x) (d x) (f x)) := by
  have h : Continuous (fun x => B x (a x) (b x) (d x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      apply_tendsto (apply_tendsto (apply_tendsto (hb.tendsto x) (ha.tendsto x))
        (hc.tendsto x)) (hd.tendsto x)
  exact (h.inner hf).neg

theorem complex_cont (hb : Continuous B) (hu : Continuous u) (hv : Continuous v)
    (hp : Continuous p) (hq : Continuous q) :
    Continuous (fun x => extendCurvature (form (B x)) (u x) (v x) (p x) (q x)) := by
  have he {a b : X → V} (ha : Continuous a) (hc : Continuous b) :
      Continuous (fun x => extendPair (form (B x)) (u x) (v x) (a x) (b x)) := by
    unfold extendPair
    have h₁ := form_cont hb hu.fst hv.fst ha hc
    have h₂ := form_cont hb hu.snd hv.snd ha hc
    have h₃ := form_cont hb hu.fst hv.snd ha hc
    have h₄ := form_cont hb hu.snd hv.fst ha hc
    fun_prop
  unfold extendCurvature
  have h₁ := he hp.fst hq.fst
  have h₂ := he hp.snd hq.snd
  have h₃ := he hp.fst hq.snd
  have h₄ := he hp.snd hq.fst
  fun_prop

omit [FiniteDimensional ℝ V] in
theorem lift_cont (e : OrthonormalBasis ι ℝ V) {z : X → Vec ι} (hz : Continuous z) :
    Continuous (fun x => lift e (z x)) := by
  unfold Isotropic.lift
  fun_prop

theorem score_cont (e : OrthonormalBasis ι ℝ V) (hb : Continuous B)
    {r : X → Vec ι × Vec ι} (hr : Continuous r) :
    Continuous (fun x => score e (r x) (B x)) := by
  have h (p : X → V × V) (hp : Continuous p) :
      Continuous (fun x => starVec (p x)) := hp.fst.prodMk hp.snd.neg
  have hu := lift_cont e hr.fst
  have hv := lift_cont e hr.snd
  exact Complex.continuous_re.comp (complex_cont hb (h _ hu) (h _ hv) hu hv)

end

end Reaction

end AncientKRF.Paper.Simons
end
