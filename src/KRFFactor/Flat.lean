import KRFFactor.Balls
import KRFWhole.Flat

/-! # Both factors are noncollapsed once the second factor is flat -/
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
theorem uniform_of_type (hi : F.IsTypeI) : F.UniformCurvature := by
  obtain ⟨C,hC,h⟩ := hi
  exact ⟨C,hC.le,fun t ht x => (h t ht x).trans
    (div_le_self hC.le (le_add_of_nonneg_right (abs_nonneg t)))⟩

omit [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] [ConnectedSpace M] in
/-- The staticity argument from H03 only needs the Kähler and curvature
conditions. We need this version before we know factor noncollapse. -/
theorem static_of_zero (hk : F.Kahler J) (hb : F.HasBK J)
    (hz : ∀ t ≤ 0, ∀ x, metricScalarAt (F.S.metric t) x = 0) {t : ℝ} (ht : t ≤ 0) :
    F.S.metric t = F.S.metric 0 := by
  apply SmoothRiemannianMetric.ext_inner
  intro x u v
  let f (s : ℝ) := (F.S.metric s).inner x u v
  have hd (s : ℝ) (hs : s ∈ Iic (0:ℝ)) : HasDerivWithinAt f 0 (Iic 0) s := by
    have h := F.equation s hs x u v
    rw [Whole.ricci_zero (hk s hs) (hb s hs) (hz s hs),mul_zero] at h
    exact h
  refine (convex_Iic (0:ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := f) (fun s hs => (hd s hs).differentiableWithinAt) ?_ ht self_mem_Iic
  intro s hs
  rw [(hd s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Iic _ s hs)]
  simp

omit [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] [ConnectedSpace M] in
theorem scalar_small (hi : F.IsTypeI) {r : ℝ} (hr : 0 < r) :
    ∃ t ≤ (0:ℝ), ∀ x, metricScalarAt (F.S.metric t) x ≤ 1/r^2 := by
  obtain ⟨C,hC,h⟩ := hi
  let R := (n:ℝ)^2 * C * r^2
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨-R,neg_nonpos.mpr hR,fun x => ?_⟩
  apply (scalar_le_norm _ x).trans
  rw [finrank_euclideanSpace_fin]
  apply (mul_le_mul_of_nonneg_left (h (-R) (neg_nonpos.mpr hR) x) (sq_nonneg _)).trans
  rw [abs_neg,abs_of_nonneg hR,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos hr)).mpr
  rw [one_mul]
  exact le_add_of_nonneg_left zero_le_one

/-- To test an arbitrary radius in the flat factor choose a sufficiently
ancient time for the other factor. The flat metric is unchanged. -/
theorem flat_factors
    (hk : F.Kahler J) (hb : F.HasBK J) (hi : F.IsTypeI)
    (hk' : G.Kahler U) (hb' : G.HasBK U) (hi' : G.IsTypeI)
    (nc : ∀ t ≤ 0, SliceNoncollapsed ((F.S.metric t).prod (G.S.metric t)) κ)
    (hz : ∀ t ≤ 0, ∀ x, metricScalarAt (G.S.metric t) x = 0) :
    F.KappaSolution J (κ / unitVol m) ∧ G.KappaSolution U (κ / unitVol n) ∧
      ∀ x, ComplexEuclidean G U x := by
  have hF : F.Noncollapsed (κ / unitVol m) := by
    intro t ht
    have h := noncollapsed_of_flat_right _ _ (G.complete t ht)
      (ricci_lower (hk' t ht) (hb' t ht)) (hz t ht) (nc t ht)
    rwa [finrank_euclideanSpace_fin] at h
  have hG : G.Noncollapsed (κ / unitVol n) := by
    intro s hs
    refine ⟨div_pos (nc s hs).1 (unitVol_pos _),fun y r hr _ => ?_⟩
    obtain ⟨t,ht,hsmall⟩ := scalar_small hi hr
    have h := (factor_bounds _ _ (F.complete t ht) (G.complete t ht)
      (ricci_lower (hk t ht) (hb t ht)) (ricci_lower (hk' t ht) (hb' t ht))
      (nc t ht) (Classical.arbitrary M) y hr
      (fun x _ z _ => by rw [hz t ht z,add_zero]; exact hsmall x)).2
    rw [static_of_zero hk' hb' hz hs]
    rw [static_of_zero hk' hb' hz ht,finrank_euclideanSpace_fin (n := n)] at h
    exact h
  have sol : G.KappaSolution U (κ / unitVol n) := ⟨hk',hb',uniform_of_type hi',hG⟩
  exact ⟨⟨hk,hb,uniform_of_type hi,hF⟩,sol,sol.flat_model hz⟩

end AncientKRF.Factor
end
