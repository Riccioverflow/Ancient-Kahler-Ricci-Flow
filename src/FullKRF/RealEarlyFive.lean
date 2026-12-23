import FullKRF.ShrinkFive
import FullKRF.PicStrictForward
import FullKRF.RealFlowPositive

/-! # Remaining cases for compact Type I flows in real dimensions four and five -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open Isotropic Isotropic.Deform Isotropic.Deform.Jacobi

namespace RealLeaf.Obstruction
variable {P : RealLeaf.{u} n} (h : P.Obstruction)
include h

/-- In dimension five every negative time slice of a possible counterexample
must be strictly PIC₂. -/
theorem strict_five (hd : n = 5) (ht : t < 0) :
    StrictPIC2 (P.flow.S.metric t) := by
  let : NeZero n := ⟨by omega⟩
  let : CompactSpace P.X := h.compact
  obtain ⟨b,hb,hs⟩ := h.early_positive
  let a := min b t
  have hab := min_le_left b t
  have ha : a < 0 := hab.trans_lt hb
  have hp : ParallelNull (P.flow.S.metric a) := by
    intro γ hγ c hc
    exact flow_parallel_null P.pic ha hγ hc
  have hr : AllNullRows (P.flow.S.metric a) := fun _ _ _ => flow_null P.pic ha
  obtain ⟨_,hn⟩ := h.nc
  exact strict_forward (realKappa_of_typeI P.pic P.typeI hn) (min_le_right b t) ht
    (strict_of_positive_five hp hr (P.pic a ha.le) (hs a hab).1 hd)

/-- In dimension four, failure of strictness at any negative time forces
a Kähler structure at every sufficiently early time. -/
theorem four_alternative (hd : n = 4) :
    (∀ t < (0:ℝ), StrictPIC2 (P.flow.S.metric t)) ∨
      ∃ b < (0:ℝ), ∀ t ≤ b, ∃ J, IsKahler (P.flow.S.metric t) J := by
  let : NeZero n := ⟨by omega⟩
  let : CompactSpace P.X := h.compact
  by_cases hT : ∀ t < (0:ℝ), StrictPIC2 (P.flow.S.metric t)
  · exact Or.inl hT
  push Not at hT
  obtain ⟨a,ha,hna⟩ := hT
  obtain ⟨b,hb,hs⟩ := h.early_positive
  refine Or.inr ⟨min a b,(min_le_left a b).trans_lt ha,fun t ht => ?_⟩
  obtain ⟨hta,htb⟩ := le_min_iff.mp ht
  have ht' := hta.trans_lt ha
  obtain ⟨_,hn⟩ := h.nc
  have hn' := mt (strict_forward (realKappa_of_typeI P.pic P.typeI hn) hta ha) hna
  unfold StrictPIC2 at hn'
  push Not at hn'
  obtain ⟨x,u,v,hu,hv⟩ := hn'
  have hp : ParallelNull (P.flow.S.metric t) := by
    intro γ hγ c hc
    exact flow_parallel_null P.pic ht' hγ hc
  have hr : AllNullRows (P.flow.S.metric t) := fun _ _ _ => flow_null P.pic ht'
  exact kahler_of_null_four (P.flow.complete t ht'.le) hp hr (P.pic t ht'.le)
    (hs t htb).1 hd hu (hv.antisymm (sec_nonneg (P.pic t ht'.le x) u v))

end RealLeaf.Obstruction

end Paper
end AncientKRF
end
