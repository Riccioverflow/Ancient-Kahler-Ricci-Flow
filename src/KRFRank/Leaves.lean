import KRFRank.ProductLimit
import KRFSphere.Four

/-! # The compact leaves of the product as holomorphic submanifolds -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Product
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle



open Set

open DifferentialGeometry.Geometry.Metric.Convergence


open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open Sphere Whole
set_option backward.isDefEq.respectTransparency false
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable {d k : ℕ}

theorem Models.leaves {C : RicciFactor.{u} d κ} (m : Models C k F J) :
    ∃ e : (C.N × CSpace k) ≃ₘ⟮(𝓡 d).prod 𝓘(ℝ,CSpace k),𝓡 n⟯ M,
      ∀ z : CSpace k, HolomorphicImmersion (C.flow.S.metric 0) C.complex
        (F.S.metric 0) J (fun x => e (x,z)) := by
  obtain ⟨e,he,hg⟩ := m
  let L := (𝓡 d).prod 𝓘(ℝ,CSpace k)
  refine ⟨e,?_⟩
  intro z
  let j := fun x : C.N => (x,z)
  have hj : ContMDiff (𝓡 d) L ∞ j := contMDiff_id.prodMk contMDiff_const
  have hd (x : C.N) (v : TangentSpace (𝓡 d) x) :
      mfderiv (𝓡 d) (𝓡 n) (fun y => e (y,z)) x v = mfderiv L (𝓡 n) e (x,z) (v,0) := by
    change mfderiv (𝓡 d) (𝓡 n) (e ∘ j) x v = _
    rw [mfderiv_comp_apply x (e.contMDiff.mdifferentiableAt (by decide))
      (hj.mdifferentiableAt (by decide))]
    unfold j
    rw [mfderiv_prod_left]
    rfl
  refine ⟨e.contMDiff.comp hj,?_,?_⟩
  · intro x v w
    rw [hd,hd,← pullbackMetricCross_inner,hg 0 le_rfl,SmoothRiemannianMetric.prod_inner]
    change (C.flow.S.metric 0).inner x v w +
      (euclideanMetric (E := CSpace k)).inner z 0 0 = _
    rw [map_zero,add_zero]
  · intro x v
    rw [hd,hd]
    have hv := he (x,z) (v,0)
    change mfderiv L (𝓡 n) e (x,z) (C.complex x v,Complex.I • (0 : CSpace k)) = _ at hv
    rw [smul_zero] at hv
    exact hv

end Product
end AncientKRF
end
