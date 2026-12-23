import FullKRF.RealHomothetic
import FullKRF.RealSymmetric

/-! # A compact Einstein factor at scale T − t with a fixed flat complement -/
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

variable [ConnectedSpace M]

theorem RealFlowCover.of_scaled_product (h : RealKappa F κ) (hi : F.IsTypeI)
    {k m : ℕ} (hd : k + m = n) (N : RealFactor.{u} k)
    {p : N.total m → M} (hp : IsLocalDiffeomorph ((𝓡 k).prod (𝓡 m)) (𝓡 n) ∞ p)
    (hc : IsCoveringMap p) (hs : Function.Surjective p)
    {T : ℝ} (hT : 0 < T)
    (hm : ∀ t ≤ (0:ℝ), ∀ x : N.total m, ∀ v w : TangentSpace ((𝓡 k).prod (𝓡 m)) x,
      (localPullMetric (F.S.metric t) p hp).inner x v w =
        (T-t) * N.g.inner x.1 v.1 w.1 +
          (euclideanMetric (E := EuclideanSpace ℝ (Fin m))).inner x.2 v.2 w.2) :
    ∃ P : RealFlowCover F, P.k = k ∧ P.m = m ∧
      (Nat.card (coveringDeckGroup P.projection) : ℝ) ≤ commonBound n κ := by
  let A : SymmetricFactor.{u} k :=
    { X := N.X, g := scaleMetric T hT N.g, symm := N.symm.scale T hT }
  have he : localPullMetric (F.S.metric 0) p hp =
      (scaleMetric T hT N.g).prod (euclideanMetric (E := EuclideanSpace ℝ (Fin m))) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [hm 0 le_rfl,SmoothRiemannianMetric.prod_inner,scaleMetric_inner,sub_zero]
  have hev (t : ℝ) (ht : t ≤ 0) (x : N.total m) (v w : TangentSpace ((𝓡 k).prod (𝓡 m)) x) :
      (localPullMetric (F.S.metric t) p hp).inner x v w =
        (scaleMetric T hT N.g).inner x.1 v.1 w.1 -
        2*t * ricciTensor (scaleMetric T hT N.g) x.1 v.1 w.1 +
          (euclideanMetric (E := EuclideanSpace ℝ (Fin m))).inner x.2 v.2 w.2 := by
    rw [hm t ht,scaleMetric_inner,ricciTensor_scaleMetric,N.einstein]
    ring
  let C : SymmetricCover (F.S.metric 0) := ⟨k,m,hd,A,p,hp,hs,hc,he⟩
  obtain ⟨hf,hb⟩ := C.deck_order h hi
  exact ⟨⟨C,hf,hev⟩,rfl,rfl,hb⟩

end Paper
end AncientKRF
end
