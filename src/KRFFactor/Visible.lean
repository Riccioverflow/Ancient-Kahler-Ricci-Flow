import KRFFactor.Detection

/-! # Detecting nonflatness of factor dilations at a fixed mark -/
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
universe u
namespace AncientKRF.Factor
set_option maxHeartbeats 1600000
variable {n : ℕ} [NeZero n]
private local instance rank_pos : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {T : ℕ → ℝ}

open Propagation Harnack.Height

/-- This argument needs no noncollapsing of the factor. It uses only the
Kähler bisectional bound and Type I, even at a terminal point of nonflatness. -/
theorem visible_dilations (hk : F.Kahler J) (hb : F.HasBK J) (hi : F.IsTypeI)
    {a : ℝ} (ha : a ≤ 0) {z : M} (hz : metricRm04At (F.S.metric a) z ≠ 0)
    (o : M) (ht : ∀ i, 0 < T i) (hu : Tendsto T atTop atTop) :
    ∃ A > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ i in atTop,
      ∃ y ∈ riemannianBallOf ((F.dilate (ht i)).metric 0) o A,
        δ ≤ (F.dilate (ht i)).scalar 0 y := by
  have bd : F.UniformCurvature := by
    obtain ⟨C,hC,b⟩ := hi
    exact ⟨C,hC.le,fun t h x => (b t h x).trans
      (div_le_self hC.le (le_add_of_nonneg_right (abs_nonneg t)))⟩
  obtain ⟨c,hc,hg⟩ := AncientFlow.curvature_lower bd ha hz
  obtain ⟨x,hx⟩ := hg (a-1) (by linarith)
  have hr : 0 < F.S.scalar (a-1) x := by
    have hp := hx.trans_le (AncientFlow.curvature hk hb (by linarith : a-1 ≤ 0) x).2
    by_contra! hh
    exact (lt_of_lt_of_le (by positivity) hp.le).not_ge
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh)
  obtain ⟨K,hK,k⟩ := cap_of_decay hi
  let L := speed (penalty (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) K) K 2
  have hl : 1 ≤ L := speed_ge (penalty_nn _ _) hK.le (by norm_num)
  have hL := zero_lt_one.trans_le hl
  refine ⟨8*L+1,by positivity,1/(8*L^2),by positivity,?_⟩
  filter_upwards [hu.eventually (eventually_ge_atTop (1:ℝ)),
    hu.eventually (eventually_ge_atTop (-(a-1))),
    hu.eventually (eventually_ge_atTop ((radius F.S o (a-1) x)^2)),
    hu.eventually (eventually_ge_atTop (1/F.S.scalar (a-1) x))] with i h1 hi' hd hR
  obtain ⟨y,hy,hpos⟩ := detect_bk hk hb k hK (by linarith : a-1 < 0) hr
    (show L = _ from rfl) o h1 hi' hd hR
  refine ⟨y,Backward.change_radius (ht i) o y hy,?_⟩
  rw [F.dilate_scalar,zero_sub,mul_neg_one]
  exact hpos

/-- Metric and scalar convergence on compact sets suffices to capture the
high points. No global surjectivity of the convergence embeddings is assumed. -/
theorem nonflat_limit (hk : F.Kahler J) (hb : F.HasBK J) (hi : F.IsTypeI)
    {a : ℝ} (ha : a ≤ 0) {z : M} (hz : metricRm04At (F.S.metric a) z ≠ 0)
    (o : M) (ht : ∀ i, 0 < T i) (hu : Tendsto T atTop atTop)
    {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    [IsManifold (𝓡 n) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
    [T2Space (TangentBundle (𝓡 n) Y)]
    (g : SmoothRiemannianMetric (𝓡 n) Y) (hg : RiemannianMetricComplete g) (q : Y)
    (D : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) Y M ∞)
    (hq : ∀ i, D i q = o)
    (hD : ∀ K : Set Y, IsCompact K → ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
      Volume.Close g ((F.dilate (ht i)).metric 0) (D i) K ε) :
    ∃ x, 0 < metricScalarAt g x ∧ metricRm04At g x ≠ 0 := by
  obtain ⟨A,hA,δ,hδ,h⟩ := visible_dilations hk hb hi ha hz o ht hu
  obtain ⟨i,hc,hy⟩ := ((hD _ (hg.closedEBall_isCompact q ((1+1)*(3*A+2))) _
    (lt_min (by norm_num : (0:ℝ) < 1/(1+1)) (half_pos hδ))).and h).exists
  obtain ⟨x,_,hx⟩ := Volume.capture g hg q hA _ (D i) hc (by rw [hq]; exact hy)
  have hp := (half_pos hδ).trans_le hx
  exact ⟨x,hp,fun h0 => hp.ne' (metricScalarAt_eq_zero_of_metricRm04At_eq_zero _ _ h0)⟩

end AncientKRF.Factor
end
