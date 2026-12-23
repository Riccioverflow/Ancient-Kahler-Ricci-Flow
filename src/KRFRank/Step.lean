import KRFRank.Adjoin
import KRFRank.GatherMetric

/-! # Iterating the holomorphic isometric plane splitting -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology

namespace AncientKRF.Product
open Descent Whole
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {P : AncientFlow 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {κ : ℝ}
variable {d k : ℕ}

attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply

local notation "C" k => 𝓘(ℝ,CSpace k)

local notation "R" => 𝓘(ℝ,ℝ)
attribute [local instance] PlaneSplit.topology PlaneSplit.charted PlaneSplit.smooth
  PlaneSplit.t2 PlaneSplit.sigma PlaneSplit.simply
variable {l : ℕ} (S : PlaneSplit P.pastFamily.metric J l) {κ' : ℝ}
  {B : RicciFactor.{u} d κ'}

attribute [local instance 3000] cspace_t2

theorem model_step (h : P.KappaSolution J κ) (hm : Models B k S.pastBase S.pastJ) :
    Models B (k+1) P J := by
  obtain ⟨f,hf,hg⟩ := adjoin S h hm
  let a := gather (𝓡 d) B.N k
  let L := (𝓡 d).prod (C (k+1))
  let T := (((𝓡 d).prod (C k)).prod R).prod R
  refine ⟨a.trans f,?_,?_⟩
  · intro x v
    have hd (w : TangentSpace L x) :
        mfderiv L 𝓘(ℝ,E) (a.trans f) x w =
          mfderiv T 𝓘(ℝ,E) f (a x) (mfderiv L T a x w) :=
      mfderiv_comp_apply x (f.contMDiff.mdifferentiableAt (by decide))
        (a.contMDiff.mdifferentiableAt (by decide)) w
    have he : mfderiv L T a x (Cover.modelRotation B.complex (k+1) x v) =
        ((Cover.modelRotation B.complex k (a x).1.1 (mfderiv L T a x v).1.1,
          (mfderiv L T a x v).2),-(mfderiv L T a x v).1.2) := gather_complex B.complex x v
    rw [hd,hd,he]
    exact hf (a x) _
  · intro t ht
    rw [← pullbackMetricCross_trans,hg t ht]
    exact gather_iso _

end AncientKRF.Product
end
