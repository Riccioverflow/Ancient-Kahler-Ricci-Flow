import KRFRank.Split
import KRFFactor.Flow
import KRFDescent.Factor

/-! # The ancient κ-solution on the complement of one common null plane -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open DifferentialGeometry.Topology.Morse

namespace AncientKRF.Product.PlaneSplit
open Descent
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false

universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {P : AncientFlow 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {κ : ℝ}

attribute [local instance] PlaneSplit.topology PlaneSplit.charted PlaneSplit.smooth
  PlaneSplit.t2 PlaneSplit.sigma PlaneSplit.simply

local notation "R" => 𝓘(ℝ,ℝ)
variable {d : ℕ} (S : PlaneSplit P.pastFamily.metric J d)

def pastJ : TangentJ 𝓘(ℝ,MorseModel d) S.N := project (project (cross S.F J))

theorem past_iso (t : ℝ) (ht : t ≤ 0) :
    pullbackMetricCross (P.S.metric t) S.F = planeMetric (S.h t) := by
  rw [← P.past_metric ht]
  exact S.iso t

theorem past_rotates : Rotates (cross S.F J) := by
  intro x
  apply (show Function.Injective (mfderiv ((𝓘(ℝ,MorseModel d).prod R).prod R) 𝓘(ℝ,E) S.F x)
    from (S.F.mfderivToContinuousLinearEquiv (by decide) x).injective)
  exact (cross_apply S.F J x ((0,0),1)).trans (S.rotate x)

def pastBase : AncientFlow 𝓘(ℝ,MorseModel d) S.N :=
  let A := Factor.changeModel P S.F
  let b (_ : ℝ) := euclideanMetric (E := ℝ)
  let B := Factor.leftFlow (a := fun t => (S.h t).prod (b t)) (b := b) A S.past_iso 0
  Factor.leftFlow (a := S.h) (b := b) B (fun _ _ => rfl) 0

theorem past_kahler (h : P.KappaSolution J κ) {t : ℝ} (ht : t ≤ 0) :
    IsKahler (planeMetric (S.h t)) (cross S.F J) := by
  rw [← S.past_iso t ht]
  exact kahler_cross S.F (h.kahler t ht)

theorem past_solution (h : P.KappaSolution J κ) :
    S.pastBase.KappaSolution S.pastJ (κ/4) := by
  obtain ⟨b,b0,bd⟩ := h.bounded
  refine ⟨fun _ ht => kahler_factor (S.past_kahler h ht) S.past_rotates,?_,⟨b,b0,?_⟩,?_⟩
  · intro t ht x
    apply bk_factor (S.past_kahler h ht) S.past_rotates
    rw [← S.past_iso t ht]
    exact bk_cross S.F (h.kahler t ht) _ (h.bk t ht _)
  · intro t ht x
    let q := ((x,(0:ℝ)),(0:ℝ))
    have e : rmNorm (planeMetric (S.h t)) q ≤ b := by
      rw [← S.past_iso t ht]
      exact (congrArg Real.sqrt (riemannNormSq_cross (P.S.metric t) S.F q)).trans_le (bd t ht _)
    exact (plane_norm (S.h t) q).symm.trans_le e
  · intro t ht
    have hn := (h.nc t ht).cross S.F
    rw [S.past_iso t ht] at hn
    rw [show κ/4 = κ/2/2 by ring]
    exact half_noncollapsed (S.h t)
      (half_noncollapsed ((S.h t).prod (euclideanMetric (E := ℝ))) hn)

end AncientKRF.Product.PlaneSplit
end
