import FullKRF.ShrinkProduct
import FullKRF.RealPinch
import KRFFactor.Inherit

/-! # Weak PIC2 and Type I pass to the leaves of a fixed metric product -/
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

open Factor
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph

theorem WeakPIC2.typeI_of_scalar (h : WeakPIC2 F)
    {C : ℝ} (hc : 0 < C)
    (hs : ∀ t ≤ 0, ∀ x, metricScalarAt (F.S.metric t) x ≤ C / (1+|t|)) : F.IsTypeI := by
  refine ⟨(n:ℝ)^2 * (18 * C) + 1,by positivity,fun t ht x => ?_⟩
  apply ((h t ht x).norm_le x).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hs t ht x)
    (show (0:ℝ) ≤ 18 by norm_num)) (sq_nonneg _)).trans
  rw [← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

variable {l m : ℕ}
  {N X : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin l)) N]
  [IsManifold (𝓡 l) ∞ N] [T2Space N]
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [IsManifold (𝓡 m) ∞ X] [T2Space X]
  {g : SmoothRiemannianMetric (𝓡 l) N} {k : SmoothRiemannianMetric (𝓡 m) X}
local notation "Iₚ" => ModelWithCorners.prod (𝓡 l) (𝓡 m)

omit [SigmaCompactSpace M] in
theorem left_pic_of_product (hp : ∀ y, PIC2 (paperRm G y)) (e : (N × X) ≃ₘ⟮Iₚ,𝓡 n⟯ M)
    (he : pullbackMetricCross G e = g.prod k) (q : X) (x : N) : PIC2 (paperRm g x) := by
  apply CompactShrink.restrict_pic (k := k) x q
  have hl : pullbackMetricCross G e = localPullMetric G e e.isLocalDiffeomorph := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [pullbackMetricCross_inner,localPullMetric_inner]
  rw [← he,hl]
  exact PIC2.local_pull e e.isLocalDiffeomorph _ (hp _)

variable [SigmaCompactSpace N] [SigmaCompactSpace X]
    {a : ℝ → SmoothRiemannianMetric (𝓡 l) N} {b : ℝ → SmoothRiemannianMetric (𝓡 m) X}

theorem WeakPIC2.inherit_product (hp : WeakPIC2 F) (hi : F.IsTypeI)
    (e : (N × X) ≃ₘ⟮Iₚ,𝓡 n⟯ M)
    (he : ∀ t ≤ 0, pullbackMetricCross (F.S.metric t) e = (a t).prod (b t))
    (p : N) (q : X) :
    ∃ (L : AncientFlow (𝓡 l) N) (R : AncientFlow (𝓡 m) X),
      L.S.metric = a ∧ R.S.metric = b ∧ WeakPIC2 L ∧ L.IsTypeI ∧ WeakPIC2 R ∧ R.IsTypeI := by
  let P := changeModel F e
  have hs : ∀ t ≤ 0, P.S.metric t = (a t).prod (b t) := he
  let L := leftFlow P hs q
  let R := rightFlow P hs p
  have hl : WeakPIC2 L := fun t ht => left_pic_of_product (hp t ht) e (he t ht) q
  have hr : WeakPIC2 R := by
    intro t ht
    let d := (Diffeomorph.prodComm (𝓡 m) (𝓡 l) X N ∞).trans e
    have hd : pullbackMetricCross (F.S.metric t) d = (b t).prod (a t) := by
      unfold d
      rw [← pullbackMetricCross_trans,he t ht,swap_isometry]
    exact left_pic_of_product (hp t ht) d hd p
  obtain ⟨C,hC,hb⟩ := hi
  let B := (n:ℝ)^2*C + 1
  have hB : 0 < B := by unfold B; positivity
  have hv (t : ℝ) (ht : t ≤ 0) (x : N) (y : X) :
      metricScalarAt (L.S.metric t) x + metricScalarAt (R.S.metric t) y ≤ B / (1+|t|) := by
    have h0 := scalar_le_norm (F.S.metric t) (e (x,y))
    rw [← metricScalar_cross (F.S.metric t) e,he t ht,metricScalarAt_productMetric,
      finrank_euclideanSpace_fin] at h0
    apply h0.trans
    apply (mul_le_mul_of_nonneg_left (hb t ht _) (sq_nonneg _)).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  refine ⟨L,R,rfl,rfl,hl,hl.typeI_of_scalar hB ?_,hr,hr.typeI_of_scalar hB ?_⟩
  · intro t ht x
    exact (le_add_of_nonneg_right (RealPropagation.RicNonneg.scalar
      ((hr t ht q).ricci q))).trans (hv t ht x q)
  intro t ht y
  exact (le_add_of_nonneg_left (RealPropagation.RicNonneg.scalar
    ((hl t ht p).ricci p))).trans (hv t ht p y)

end Paper
end AncientKRF
end
