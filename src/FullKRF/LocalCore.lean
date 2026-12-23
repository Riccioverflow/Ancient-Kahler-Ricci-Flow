import FullKRF.LocalKahler

/-! # A fixed terminal core and the transported lower volume ratios -/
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


section Dist
omit [T2Space M] [SigmaCompactSpace M]

theorem cap_nonneg (S : SolutionFamily (I := 𝓡 n) (M := M)) (p : M) (t : ℝ) (y : M) :
    0 ≤ capDist S p t y := ENNReal.toReal_nonneg

theorem cap_eq (hx : capDist S p t x < 1/2) :
    capDist S p t x = (riemannianEDistOf (S.metric t) p x).toReal := by
  unfold capDist at *
  rcases le_total (riemannianEDistOf (S.metric t) p x) (ENNReal.ofReal (1/2)) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h, ENNReal.toReal_ofReal (by norm_num)] at hx
  exact (lt_irrefl _ hx).elim

theorem cap_edist (hx : capDist S p t x < 1/2) :
    riemannianEDistOf (S.metric t) p x = ENNReal.ofReal (capDist S p t x) := by
  have he : riemannianEDistOf (S.metric t) p x ≤ ENNReal.ofReal (1/2) := by
    by_contra! hh
    rw [capDist,min_eq_right hh.le,ENNReal.toReal_ofReal (by norm_num)] at hx
    exact lt_irrefl _ hx
  rw [cap_eq hx,ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)]

theorem cap_le (hr : 0 ≤ r) (hy : y ∈ riemannianClosedBallOf (S.metric t) p r) :
    capDist S p t y ≤ r := by
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((min_le_left (riemannianEDistOf (S.metric t) p y) (ENNReal.ofReal (1/2))).trans hy)
  rwa [ENNReal.toReal_ofReal hr] at he

theorem cap_step (hx : capDist S p t x < 1/2) (hr : 0 ≤ r)
    (hy : y ∈ riemannianClosedBallOf (S.metric t) x r) :
    capDist S p t y ≤ capDist S p t x + r := by
  have hn := cap_nonneg S p t x
  apply cap_le (add_nonneg hn hr)
  apply (riemannianEDistOf_triangle _ _ x _).trans
  rw [cap_edist hx,ENNReal.ofReal_add hn hr]
  exact add_le_add le_rfl hy

end Dist

structure UnitFlow (S : SolutionFamily (I := 𝓡 n) (M := M)) (J : TangentJ (𝓡 n) M)
    (p : M) (D κ : ℝ) : Prop extends LocalKahler S J D where
  short : D ≤ 1
  compactOne : IsCompact (riemannianClosedBallOf (S.metric 0) p 1)
  positive : 0 < κ
  lower : ENNReal.ofReal κ ≤ Factor.vol (S.metric 0) p 1

/-- Over this interval the small terminal ball stays near its center. -/
def Retains (S : SolutionFamily (I := 𝓡 n) (M := M)) (p : M) (a : ℝ) : Prop :=
  ∀ t ∈ Icc a 0, ∀ y ∈ riemannianClosedBallOf (S.metric 0) p (1/16),
    capDist S p t y ≤ 1/8

namespace UnitFlow
variable (h : UnitFlow S J p D κ)
include h

theorem subcompact (ht : t ∈ Icc (-D) 0) (hx : capDist S p t x ≤ 3/8)
    (hr : 0 ≤ r) (hl : r ≤ 1/2) :
    IsCompact (riemannianClosedBallOf (S.metric t) x r) := by
  apply (h.toLocalKahler.compact h.compactOne ht).of_isClosed_subset
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
  intro y hy
  apply (riemannianEDistOf_triangle _ _ x _).trans
  rw [cap_edist (show capDist S p t x < 1/2 by linarith)]
  refine (add_le_add le_rfl hy).trans ?_
  rw [← ENNReal.ofReal_add (cap_nonneg _ _ _ _) hr]
  exact ENNReal.ofReal_le_ofReal (by linarith)

variable [NeZero n]

theorem growth (ha : -D ≤ a) (hh : Retains S p a) (ht : t ∈ Icc a 0)
    (hx : capDist S p t x < 3/8) (hr : 0 < r) (hl : r ≤ 1/2) :
    ENNReal.ofReal (κ / 8^n * r^n) ≤ Factor.vol (S.metric t) x r := by
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  have ht' : t ∈ Icc (-D) 0 := ⟨ha.trans ht.1,ht.2⟩
  have hc₀ := h.compactOne.of_isClosed_subset isClosed_closure
    (closure_minimal (riemannianBallOf_subset_riemannianClosedBallOf_of_le _ _ le_rfl)
      h.compactOne.isClosed)
  have hv₀ := relative_bishop (κ := κ) (by norm_num : (0:ℝ) < 1/16) (by norm_num)
    hc₀ (h.ricci h.zero) (by simpa using h.lower)
  have hc := h.subcompact ht' hx.le (by norm_num : (0:ℝ) ≤ 1/2) le_rfl
  apply relative_bishop hr hl (hc.of_isClosed_subset isClosed_closure
    (closure_minimal (riemannianBallOf_subset_riemannianClosedBallOf_of_le _ _ le_rfl) hc.isClosed))
    (h.ricci ht')
  rw [div_mul_eq_mul_div, mul_div_assoc,← div_pow,show (1:ℝ)/2/8 = 1/16 by norm_num]
  have ho : IsOpen (riemannianBallOf (S.metric 0) p (1/16)) :=
    isOpen_lt (Comparison.Distance.continuous_riemannianEDist _ _) continuous_const
  refine hv₀.trans ((h.vol ht' ho).trans (MeasureTheory.measure_mono ?_))
  intro y hy
  have hd := hh t ht y (riemannianBallOf_subset_riemannianClosedBallOf_of_le _ _ le_rfl hy)
  refine lt_of_le_of_lt (riemannianEDistOf_triangle _ _ p _) ?_
  rw [riemannianEDistOf_comm _ x p,cap_edist (show capDist S p t x < 1/2 by linarith),
    cap_edist (show capDist S p t y < 1/2 by linarith),
    ← ENNReal.ofReal_add (cap_nonneg _ _ _ _) (cap_nonneg _ _ _ _)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1/2)).mpr (by linarith)

end UnitFlow

end Paper
end AncientKRF
end
