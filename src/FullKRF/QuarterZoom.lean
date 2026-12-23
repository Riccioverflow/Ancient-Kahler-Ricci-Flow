import FullKRF.LocalZoom

/-! # The original relatively compact ball and the normalized interior cylinder -/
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


variable {T : ℝ}

theorem LocalKahler.quarter_zoom [NeZero n] (h : LocalKahler S J T)
    (hr : 0 < r) (hκ : 0 < κ)
    (hc : IsCompact (closure (riemannianBallOf (S.metric 0) p r)))
    (hv : ENNReal.ofReal (κ*r^n) ≤ Factor.vol (S.metric 0) p r)
    (hx : x ∈ riemannianBallOf (S.metric 0) p (r/4))
    (hD : 0 < D) (hD' : D ≤ 1) (hT : 2*(D/8)*r^2 ≤ T) (hq : 0 < 4/r^2) :
    UnitFlow (parabolicSolution S 0 (4/r^2) hq) J x D (κ / 2^n) := by
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  obtain ⟨hc',hv'⟩ := quarter_center hr hc (h.ricci h.zero) hv hx
  have he : 1/Real.sqrt (4/r^2) = r/2 := by
    rw [Real.sqrt_div (by norm_num),Real.sqrt_sq hr.le,show Real.sqrt 4 = 2 by norm_num,div_div_eq_mul_div,one_mul]
  have hl : -T ≤ 0-D/(4/r^2) := by
    rw [div_div_eq_mul_div]
    linarith
  refine ⟨h.zoom hq le_rfl hD hl,hD',?_,by positivity,?_⟩
  · rwa [zoom_closed,he]
  · rw [parabolicSolution_metric_apply_zero]
    have hvol := zoom_volume (x := x) (S.metric 0) hq
      (by positivity : 0 < κ / 2^n) zero_lt_one (by rwa [he])
    simpa using hvol

omit [T2Space M] [SigmaCompactSpace M] in
theorem unzoom_scalar (S : SolutionFamily (I := 𝓡 n) (M := M)) (x : M) (hr : 0 < r)
    (hq : 0 < 4/r^2) (ht : t ∈ Icc (-(D/8)*r^2) 0)
    (h : ∀ s ∈ Icc (-D/2) 0, (parabolicSolution S 0 (4/r^2) hq).scalar s x ≤ C) :
    S.scalar t x ≤ (4*C)/r^2 := by
  have hs : t*(4/r^2) ∈ Icc (-D/2) 0 := by
    refine ⟨?_,mul_nonpos_of_nonpos_of_nonneg ht.2 hq.le⟩
    rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hr)]
    linarith [ht.1]
  have hv := h _ hs
  rw [parabolicSolution_scalar] at hv
  change (4/r^2)⁻¹ * S.scalar (0+t*(4/r^2)/(4/r^2)) x ≤ C at hv
  rw [mul_div_cancel_right₀ _ hq.ne',zero_add,← div_eq_inv_mul,div_le_iff₀ hq] at hv
  exact hv.trans_eq (by ring)

end Paper
end AncientKRF
end
