import FullKRF.LocalCore

/-! # Parabolic rescaling of local solutions and their volume ratios -/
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
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Metric.Family
variable {S : SolutionFamily (I := 𝓡 n) (M := M)} {i m : ℕ} {Q C ε : ℝ}
variable {D a r : ℝ} {p x y : M}


theorem zoom_volume (G : SmoothRiemannianMetric (𝓡 n) M) (hq : 0 < Q)
    (hκ : 0 < κ) (hr : 0 < r)
    (hv : ENNReal.ofReal (κ * (r/Real.sqrt Q)^n) ≤ Factor.vol G x (r/Real.sqrt Q)) :
    ENNReal.ofReal (κ * r^n) ≤ Factor.vol (scaleMetric Q hq G) x r := by
  have hp := Real.sqrt_pos.mpr hq
  have h := scale_volume_test G hq x κ (r/Real.sqrt Q)
  rw [finrank_euclideanSpace_fin,mul_div_cancel₀ _ hp.ne',
    ← ENNReal.ofReal_pow hr.le,← ENNReal.ofReal_pow (div_pos hr hp).le,
    ← ENNReal.ofReal_mul hκ.le,← ENNReal.ofReal_mul hκ.le] at h
  exact h.mpr hv

omit [T2Space M] [SigmaCompactSpace M] in
theorem zoom_closed (S : SolutionFamily (I := 𝓡 n) (M := M)) (t : ℝ) (hq : 0 < Q)
    (x : M) (r : ℝ) :
    riemannianClosedBallOf ((parabolicSolution S t Q hq).metric 0) x r =
      riemannianClosedBallOf (S.metric t) x (r/Real.sqrt Q) := by
  rw [parabolicSolution_metric_apply_zero]
  have hh := riemannianClosedBallOf_scaleMetric _ hq (S.metric t) x (r/Real.sqrt Q)
  rwa [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hq).ne'] at hh

namespace LocalKahler
variable {H : ℝ}
omit [SigmaCompactSpace M]

theorem zoom (h : LocalKahler S J D) (hq : 0 < Q)
    (ht : t ≤ 0) (hH : 0 < H) (hl : -D ≤ t - H/Q) :
    LocalKahler (parabolicSolution S t Q hq) J H := by
  have hm (s : ℝ) (hs : s ∈ Icc (-H) 0) : t+s/Q ∈ Icc (-D) 0 := by
    refine ⟨hl.trans ?_,(add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg hs.2 hq.le)).trans ht⟩
    have hb := div_le_div_of_nonneg_right hs.1 hq.le
    rw [neg_div] at hb
    linarith
  exact ⟨hH,isSolutionOn_parabolicClosedWindow S h.solves hq hH.le
    (fun _ hs => ⟨hl.trans hs.1,hs.2.trans ht⟩)
    (fun _ hs => ⟨hl.trans_lt hs.1,hs.2.trans_le ht⟩),
    fun s hs => (h.kahler _ (hm s hs)).scale hq,
    fun s hs x => (h.bk _ (hm s hs) x).scale (h.kahler _ (hm s hs)) hq⟩

theorem restrict_start (h : LocalKahler S J D) (ha : -D ≤ a) (ha' : a < 0) :
    IsSolutionOn S (RealTimeInterval.closed a 0 ha'.le) :=
  isSolutionOn_timeRestrict h.solves (fun _ hu => ⟨ha.trans hu.1,hu.2⟩)
    (fun _ hu => ⟨ha.trans_lt hu.1,hu.2⟩)

end LocalKahler

end Paper
end AncientKRF
end
