import KRFScaleLower.Control
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.TimeInterval

namespace AncientKRF
set_option maxHeartbeats 850000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ t q d : ℝ}
open DifferentialGeometry.RicciFlow
variable [NeZero (Module.finrank ℝ E)]

/-- Quantitative backward nonvanishing for a bounded complete ancient
Ricci flow. No Kähler or noncollapsing hypothesis is needed here. -/
theorem AncientFlow.curvature_lower (hb : F.UniformCurvature) {a : ℝ} (ha : a ≤ 0)
    {p : M} (hp : metricRm04At (F.S.metric a) p ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ≤ a, ∃ x, c / (1+|t|) < rmNorm (F.S.metric t) x := by
  let R := rmNorm (F.S.metric a) p
  let η := compactCurvatureControlTime (Module.finrank ℝ E) 1
  let c := min η (R/3)
  have hr : 0 < R := rmNorm_positive _ _ hp
  have he : 0 < η := compactCurvatureControlTime_pos _ _
  have hc : 0 < c := lt_min he (by positivity)
  refine ⟨c,hc,fun t ht => ?_⟩
  let q := c / (1+|t|)
  have hq : 0 < q := by unfold q; positivity
  have hqc : q ≤ c := div_le_self hc.le (le_add_of_nonneg_right (abs_nonneg _))
  have small : 2*q < R := by linarith [show c ≤ R/3 from min_le_right _ _]
  rcases ht.eq_or_lt with rfl | lt
  · exact ⟨p,lt_trans (by linarith : q < 2*q) small⟩
  by_contra! no
  have hd : 0 < (a-t)*q := mul_pos (sub_pos.mpr lt) hq
  have htime : (a-t)*q ≤ η := by
    have ht' : a-t ≤ 1+|t| := by linarith [neg_le_abs t]
    calc
      _ ≤ (1+|t|)*q := mul_le_mul_of_nonneg_right ht' hq.le
      _ = c := mul_div_cancel₀ _ (by positivity : (1:ℝ)+|t| ≠ 0)
      _ ≤ η := min_le_left _ _
  have hlast : t+(a-t)*q/q = a := by rw [mul_div_cancel_right₀ _ hq.ne']; ring
  have b := AncientFlow.forward_control hb hq hd htime (hlast.trans_le ha) no p
  rw [hlast] at b
  exact small.not_ge b

/-- On a nonflat Kähler κ-solution the scalar upper bound of order
1/(1+|t|) is sharp somewhere on every sufficiently early time slice. -/
theorem AncientFlow.KappaSolution.scalar_lower (h : F.KappaSolution J κ)
    {a : ℝ} (ha : a ≤ 0) {p : M} (hp : metricRm04At (F.S.metric a) p ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ≤ a, ∃ x, c / (1+|t|) < F.S.scalar t x := by
  let N : ℝ := 2 * (Module.finrank ℝ E : ℝ)^2
  have hN : 0 < N := by
    have hpos : 0 < Module.finrank ℝ E := NeZero.pos _
    unfold N
    positivity
  obtain ⟨c,hc,b⟩ := AncientFlow.curvature_lower h.bounded ha hp
  refine ⟨c/N,div_pos hc hN,fun t ht => ?_⟩
  obtain ⟨x,hx⟩ := b t ht
  refine ⟨x,?_⟩
  rw [div_right_comm, div_lt_iff₀ hN,mul_comm _ N]
  exact hx.trans_le (h.curvature (ht.trans ha) x).2

end AncientKRF
