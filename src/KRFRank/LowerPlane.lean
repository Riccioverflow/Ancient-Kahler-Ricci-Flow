import KRFRank.BlowdownRank
import KRFRank.Uniform

/-! # Counting directions with a uniform Ricci lower bound at the dilation scale -/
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
namespace Backward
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


open Product Whole DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
set_option backward.isDefEq.respectTransparency false


variable {d k : ℕ} {c a : ℝ} {g : SmoothRiemannianMetric (𝓡 n) M} {x : M}

/-- At least d real directions whose Ricci eigenvalues are bounded below by a. -/
def LowerPlane (g : SmoothRiemannianMetric (𝓡 n) M) (x : M) (d : ℕ) (a : ℝ) : Prop :=
  ∃ L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] TangentSpace (𝓡 n) x, Function.Injective L ∧
    ∀ v, a * g.inner x (L v) (L v) ≤ ricciTensor g x (L v) (L v)

omit [SigmaCompactSpace M] in
theorem LowerPlane.rank (h : LowerPlane g x d a) (ha : 0 < a) :
    d ≤ ricciRank g x := by
  obtain ⟨L,hi,hl⟩ := h
  rw [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)]
  apply Factor.positive_rank g x L
  intro v hv
  have hn : L v ≠ 0 := fun hz => hv (hi (hz.trans (map_zero _).symm))
  exact (mul_pos ha (g.pos _ _ hn)).trans_le (hl v)

open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

/-- Push the positive directions through the fixed product isometry. -/
theorem plane_of_model {C : RicciFactor.{u} d c} (hm : Product.Models C k F J)
    {t : ℝ} (ht : t ≤ 0) (hp : ∀ y v, a * (C.flow.S.metric t).inner y v v ≤
      ricciTensor (C.flow.S.metric t) y v v) (x : M) :
    LowerPlane (F.S.metric t) x d a := by
  obtain ⟨e,_,he⟩ := hm
  obtain ⟨z,rfl⟩ := e.surjective x
  let D := (e.mfderivToContinuousLinearEquiv (by decide) z).toLinearEquiv
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] TangentSpace (𝓡 n) (e z) :=
    D.toLinearMap.comp (LinearMap.inl ℝ _ _)
  refine ⟨L,fun _ _ hh => congrArg Prod.fst (D.injective hh),?_⟩
  intro v
  have hr := ricciTensor_cross (F.S.metric t) e z (v,0) (v,0)
  have hg := pullbackMetricCross_inner (F.S.metric t) e z (v,0) (v,0)
  rw [he t ht,ricciTensor_productMetric,euclideanMetric_ricciTensor,add_zero] at hr
  rw [he t ht,SmoothRiemannianMetric.prod_inner] at hg
  change (C.flow.S.metric t).inner z.1 v v +
    (euclideanMetric (E := CSpace k)).inner z.2 0 0 = (F.S.metric t).inner (e z) (L v) (L v) at hg
  rw [map_zero,add_zero] at hg
  exact (congrArg (a * ·) hg.symm).trans_le ((hp z.1 v).trans_eq hr)

theorem lower_of_compact_model {C : RicciFactor.{u} d c} [CompactSpace C.N]
    (hm : Product.Models C k F J) :
    ∃ a > (0:ℝ), ∀ᶠ T in atTop, ∀ hT : 0 < T, ∀ x,
      LowerPlane ((F.dilate hT).metric 0) x d a := by
  obtain ⟨a,ha,hl⟩ := uniform_scaled_lower C.solution
  refine ⟨a,ha,?_⟩
  filter_upwards [hl] with T hT ht x
  have hr : ∀ y v, (T⁻¹ * a) * (C.flow.S.metric (-T)).inner y v v ≤
      ricciTensor (C.flow.S.metric (-T)) y v v := by
    intro y v
    rw [mul_assoc,inv_mul_le_iff₀ ht]
    exact hT y v
  obtain ⟨L,hi,hL⟩ := plane_of_model hm (neg_nonpos.mpr ht.le) hr x
  refine ⟨L,hi,?_⟩
  intro v
  rw [F.dilate_metric,zero_sub,mul_neg_one,scaleMetric_inner,ricciTensor_scaleMetric,
    mul_left_comm a T⁻¹,← mul_assoc]
  exact hL v

end Backward
end AncientKRF
end
