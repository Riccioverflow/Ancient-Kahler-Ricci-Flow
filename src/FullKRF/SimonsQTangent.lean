import FullKRF.SimonsQMinimum
import FullKRF.SimonsQBounds
import FullKRF.SimonsQEstimate
import FullKRF.SimonsQTrajectory

/-! # Preservation and the dual tangent inequality for PIC₂ in an invariant subspace -/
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

variable [DecidableEq ι]

def weak (e : OrthonormalBasis ι ℝ V) (T : 𝓡) := ∀ p ∈ planes ι, 0 ≤ score e p T

theorem preserves {u : ℝ → 𝓡} (hs : System H) (hu : ∀ t, Curvature H (u t))
    (h₀ : weak e (u 0)) (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt u (Q e (u t)) t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), weak e (u t) := by
  have hc : ContinuousAt u 0 := hd.self_of_nhds.continuousAt
  have hb := hc.eventually (score_bound e h₀)
  have hk := hc.eventually (Metric.closedBall_mem_nhds (u 0) zero_lt_one)
  obtain ⟨L,hL⟩ := bound_frames e (u 0)
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (hd.and (hk.and hb))
  have hp (s : ℝ) (hs' : s ∈ Icc 0 (δ/2)) := h
    (show s ∈ Metric.ball 0 δ by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs'.1]
      exact hs'.2.trans_lt (half_lt_self hδ))
  let A := 4*(Fintype.card ι : ℝ)^2*(4*L+4)
  have hh : ContinuousOn (fun p : ℝ × Pairs => score e p.2 (u p.1))
      (Icc 0 (δ/2) ×ˢ planes ι) := by
    intro z hz
    have h' : ContinuousAt (fun p : ℝ × Pairs => (u p.1,p.2)) z :=
      ((hp z.1 hz.1).1.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
    have hy : Continuous (fun z : 𝓡 × Pairs => score e z.2 z.1) :=
      score_cont e continuous_fst continuous_snd
    exact (hy.continuousAt.comp h').continuousWithinAt
  have he := moving_minimum (b := δ/2) (compact_planes ι) (L := A) (f := fun t p => score e p (u t))
    (g := fun t p => score e p (Q e (u t))) hh h₀
    (fun t ht p _ => (score e p).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hp t ⟨ht.1.le,ht.2⟩).1)
    (fun t ht p hp' hn hm =>
      inward (p := p) hs (hu t) e (hL _ (hp t ⟨ht.1.le,ht.2⟩).2.1 (alg hs (hu t))) hp' hn
        ((hp t ⟨ht.1.le,ht.2⟩).2.2 p hp') (fun a b h => hm (a,b) h))
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with t ht
  exact he t ⟨ht.1.le,ht.2.le⟩

theorem tangent (hs : System H) (hr : Curvature H R) (hw : weak e R)
    (p : 𝓡 →ₗ[ℝ] ℝ) (hp : ∀ T, Curvature H T → weak e T → 0 ≤ p T) (hz : p R = 0) :
    0 ≤ p (Q e R) := by
  obtain ⟨u,hu,hC,hd⟩ := trajectory hs hr e
  have hv : weak e (u 0) := by rwa [hu]
  have hh : HasDerivAt (fun t => p (u t)) (p (Q e (u 0))) 0 :=
    p.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd.self_of_nhds
  rw [hu] at hh
  apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hh).mono_left (nhdsGT_le_nhdsNE 0))
  filter_upwards [preserves hs hC hv hd,self_mem_nhdsWithin] with t ht ht'
  rw [slope_def_field]
  rw [hu,hz,sub_zero,sub_zero]
  exact div_nonneg (hp _ (hC t) ht) (le_of_lt ht')

end Reaction

end AncientKRF.Paper.Simons
end
