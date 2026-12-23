import KRFFactor.Flow
import KRFFactor.Block
import KRFFactor.Balls

/-! # From fixed product metrics to Kähler ancient flows of Type I -/
noncomputable section
open Bundle Manifold Set Filter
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
universe u v w
namespace AncientKRF.Factor
set_option maxHeartbeats 3000000
variable {n : ℕ}
open scoped Eternal
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {T : ℕ → ℝ}
variable {a : ℝ → SmoothRiemannianMetric (𝓡 n) M}

variable {m : ℕ}
  {X : Type v} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [IsManifold (𝓡 m) ∞ X] [T2Space X] [SigmaCompactSpace X]
  {G : AncientFlow (𝓡 m) X} {U : TangentJ (𝓡 m) X} {κ : ℝ}
variable {j : ℕ}
  {Z : Type w} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin j)) Z]
  [IsManifold (𝓡 j) ∞ Z] [T2Space Z] [SigmaCompactSpace Z]
  [ConnectedSpace Z]
  {P : AncientFlow (𝓡 j) Z} {W : TangentJ (𝓡 j) Z} {q : X}


open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

private theorem typeI_of_scalar (hk : F.Kahler J) (hb : F.HasBK J)
    {C : ℝ} (hc : 0 < C)
    (hs : ∀ t ≤ 0, ∀ x, metricScalarAt (F.S.metric t) x ≤ C / (1+|t|)) : F.IsTypeI := by
  let A := 2 * (n:ℝ)^2
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨A*C+1,by positivity,fun t ht x => ?_⟩
  have he := (pointwise_pinching (hk t ht) x (hb t ht x)).2
  rw [finrank_euclideanSpace_fin] at he
  apply he.trans
  apply (mul_le_mul_of_nonneg_left (hs t ht x) ha).trans
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

variable {b : ℝ → SmoothRiemannianMetric (𝓡 m) X}

/-- Only the total flow is assumed to be a κ-solution. Neither the flow PDE
nor any curvature, completeness or noncollapsing bound is assumed separately
on either family of factor metrics. The time domain includes zero. -/
theorem inherit_flows (hp : P.KappaSolution W κ)
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ Z) (hj : Preserves e W J U)
    (he : ∀ t ≤ 0, pullbackMetricCross (P.S.metric t) e = (a t).prod (b t))
    (p : M) (q : X) :
    ∃ (F : AncientFlow (𝓡 n) M) (G : AncientFlow (𝓡 m) X),
      F.S.metric = a ∧ G.S.metric = b ∧
      F.Kahler J ∧ F.HasBK J ∧ F.IsTypeI ∧ G.Kahler U ∧ G.HasBK U ∧ G.IsTypeI := by
  let R := changeModel P e
  have hs : ∀ t ≤ 0, R.S.metric t = (a t).prod (b t) := he
  let F := leftFlow R hs q
  let G := rightFlow R hs p
  have hgeom (t : ℝ) (ht : t ≤ 0) := geometry_slices e hj (he t ht)
    (hp.kahler t ht) (hp.bk t ht)
  have hk : F.Kahler J := fun t ht => (hgeom t ht p q).1
  have hb : F.HasBK J := fun t ht x => (hgeom t ht x q).2.2.1
  have hk' : G.Kahler U := fun t ht => (hgeom t ht p q).2.1
  have hb' : G.HasBK U := fun t ht y => (hgeom t ht p y).2.2.2
  obtain ⟨C,hC,hi⟩ := hp.typeI
  let L := (j:ℝ)^2*C + 1
  have hl : 0 < L := by unfold L; positivity
  have hv (t : ℝ) (ht : t ≤ 0) (x : M) (y : X) :
      metricScalarAt (F.S.metric t) x + metricScalarAt (G.S.metric t) y ≤ L / (1+|t|) := by
    have h0 := scalar_le_norm (P.S.metric t) (e (x,y))
    rw [← metricScalar_cross (P.S.metric t) e,he t ht,metricScalarAt_productMetric,
      finrank_euclideanSpace_fin] at h0
    apply h0.trans
    apply (mul_le_mul_of_nonneg_left (hi t ht _) (sq_nonneg _)).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  refine ⟨F,G,rfl,rfl,hk,hb,typeI_of_scalar hk hb hl ?_,
    hk',hb',typeI_of_scalar hk' hb' hl ?_⟩
  · intro t ht x
    exact (le_add_of_nonneg_right
      (pointwise_pinching (hk' t ht) q (hb' t ht q)).1).trans (hv t ht x q)
  · intro t ht y
    exact (le_add_of_nonneg_left
      (pointwise_pinching (hk t ht) p (hb t ht p)).1).trans (hv t ht p y)

end AncientKRF.Factor
end
