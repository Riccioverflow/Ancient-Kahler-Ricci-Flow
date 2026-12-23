import KRFFactor.Sequence
import KRFProduct.Transfer

/-! # Uniform bounds on the two factors from the original product flow -/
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
universe u v
namespace AncientKRF.Factor
set_option maxHeartbeats 1600000
variable {n : ℕ} [NeZero n]
open scoped Eternal
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {T : ℕ → ℝ}
variable {o : M} {ht : ∀ i, 0 < T i}

variable {m : ℕ} [NeZero m]
  {X : Type v} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [IsManifold (𝓡 m) ∞ X] [T2Space X] [SigmaCompactSpace X]
  [T2Space (TangentBundle (𝓡 m) X)] [ConnectedSpace X]
  {G : AncientFlow (𝓡 m) X} {U : TangentJ (𝓡 m) X} {κ : ℝ}

omit [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] [ConnectedSpace M] in
theorem scalar_bound (hi : F.IsTypeI) :
    ∃ A > (0:ℝ), ∀ t : ℝ, ∀ h : 0 < t, ∀ x,
      metricScalarAt ((F.dilate h).metric 0) x ≤ A := by
  obtain ⟨C,hC,b⟩ := AncientFlow.dilate_typeI hi
  refine ⟨(n:ℝ)^2*C+1,by positivity,fun t h x => ?_⟩
  have hc := b t h 0 zero_lt_one x
  rw [sub_zero,div_one] at hc
  apply (scalar_le_norm _ x).trans
  rw [finrank_euclideanSpace_fin]
  exact (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)

omit [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] [ConnectedSpace M]
    [NeZero m] [T2Space (TangentBundle (𝓡 m) X)] [ConnectedSpace X] in
theorem product_noncollapsed {Z : Type*} [TopologicalSpace Z] {d : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Z] [IsManifold (𝓡 d) ∞ Z]
    [T2Space Z] [SigmaCompactSpace Z]
    {P : AncientFlow (𝓡 d) Z} (hp : P.Noncollapsed κ)
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 d⟯ Z)
    (he : ∀ t ≤ 0, Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (P.S.metric t) e =
      (F.S.metric t).prod (G.S.metric t)) :
    ∀ t ≤ 0, SliceNoncollapsed ((F.S.metric t).prod (G.S.metric t)) κ := by
  intro t ht
  rw [← he t ht]
  exact (hp t ht).cross e

omit [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] [ConnectedSpace M]
    [NeZero m] [T2Space (TangentBundle (𝓡 m) X)] [ConnectedSpace X] in
theorem product_scaled
    (nc : ∀ t ≤ 0, SliceNoncollapsed ((F.S.metric t).prod (G.S.metric t)) κ)
    {t : ℝ} (h : 0 < t) :
    SliceNoncollapsed (((F.dilate h).metric 0).prod ((G.dilate h).metric 0)) κ := by
  rw [F.dilate_metric,G.dilate_metric,zero_sub,mul_neg_one,← scaleMetric_prod]
  exact (noncollapse_scale_iff _ _ _).mpr (nc _ (neg_nonpos.mpr h.le))

/-- One common radius and positive constants valid at every mark for all
positive dilation scales. Neither factor is assumed noncollapsed. -/
theorem uniform_balls
    (hk : F.Kahler J) (hb : F.HasBK J) (hi : F.IsTypeI)
    (hk' : G.Kahler U) (hb' : G.HasBK U) (hi' : G.IsTypeI)
    (nc : ∀ t ≤ 0, SliceNoncollapsed ((F.S.metric t).prod (G.S.metric t)) κ) :
    ∃ r > (0:ℝ), ∃ v > (0:ℝ), ∃ w > (0:ℝ),
      ∀ t : ℝ, ∀ h : 0 < t, ∀ p : M, ∀ q : X,
      ENNReal.ofReal v ≤ vol ((F.dilate h).metric 0) p r ∧
      ENNReal.ofReal w ≤ vol ((G.dilate h).metric 0) q r := by
  obtain ⟨A,hA,a⟩ := scalar_bound hi
  obtain ⟨B,hB,b⟩ := scalar_bound hi'
  let r := (Real.sqrt (A+B))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have he : 1/r^2 = A+B := by
    rw [show r = (Real.sqrt (A+B))⁻¹ from rfl,inv_pow,one_div,inv_inv,Real.sq_sqrt (by positivity)]
  have hκ := (nc 0 le_rfl).1
  have hm := unitVol_pos m
  have hn := unitVol_pos n
  refine ⟨r,hr,κ / unitVol m * r^n,by positivity,κ / unitVol n * r^m,by positivity,?_⟩
  intro t h p q
  have ht : t * (0-1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h.le (by norm_num)
  have hh := factor_bounds _ _ (dilation_complete F h zero_lt_one)
    (dilation_complete G h zero_lt_one) (by
      rw [F.dilate_metric]
      exact ricci_lower ((hk _ ht).scale _) (fun x => (hb _ ht x).scale (hk _ ht) _))
    (by
      rw [G.dilate_metric]
      exact ricci_lower ((hk' _ ht).scale _) (fun x => (hb' _ ht x).scale (hk' _ ht) _))
    (product_scaled nc h) p q hr (fun x _ y _ => (add_le_add (a t h x) (b t h y)).trans_eq he.symm)
  simp only [finrank_euclideanSpace_fin] at hh
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hr.le,ENNReal.ofReal_pow hr.le]
  exact hh

end AncientKRF.Factor
end
