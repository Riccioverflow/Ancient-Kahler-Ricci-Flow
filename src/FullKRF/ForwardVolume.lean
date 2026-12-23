import FullKRF.ForwardExtension
import KRFScaleLower.Slab
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.FiniteTime

/-! # Uniform lower volume bounds at controlled curvature scales on compact forward solutions -/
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
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.RicciFlow

namespace Forward

variable [CompactSpace M] {T : ℝ}

open DifferentialGeometry.RicciFlow.Noncollapsing
variable [ConnectedSpace M] (P : FlowTo G T)

def VolumeAt (G : SmoothRiemannianMetric (𝓡 n) M) (κ r : ℝ) : Prop :=
  ∀ x, ENNReal.ofReal κ * ENNReal.ofReal r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤
    riemannianVolumeMeasure (𝓡 n) M G (riemannianBallOf G x r)

theorem volume :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Ico 0 T, ∀ r : ℝ, 0 < r → r ≤ 1 → r^2 ≤ t →
      (∀ u ∈ Icc 0 t, ∀ x, r^2 * rmNorm (P.S.metric u) x ≤ 1) →
      VolumeAt (P.S.metric t) κ r := by
  obtain ⟨κ,hκ,_,h⟩ :=
    Perelman.no_local_collapsing P.time_pos P.S P.isSolution zero_lt_one
  refine ⟨κ,hκ,?_⟩
  intro t ht r hr hr₁ hr₂ hbound x
  let D := RealTimeInterval.closedOpen 0 T P.time_pos
  let B : FlowMetricBall P.S (⟨t,ht⟩ : D.FlowTime) := ⟨x,r,hr⟩
  have hm : B.IsRmControlled := by
    refine ⟨fun y hy => ⟨(sub_nonneg.mpr hr₂).trans hy.1,hy.2.trans_lt ht.2⟩,?_⟩
    intro u hu y _
    have hh := hbound u ⟨(sub_nonneg.mpr hr₂).trans hu.1,hu.2⟩ y
    have hl := pow_le_pow_left₀ (mul_nonneg (sq_nonneg r) (show 0 ≤ rmNorm (P.S.metric u) y from Real.sqrt_nonneg _)) hh 2
    rw [mul_pow,← pow_mul,rmNorm_square,one_pow] at hl
    exact hl
  have hh := (h ⟨t,ht⟩ B hr₁ hm).2
  rw [FlowMetricBall.volume,Analysis.Integration.Measure.Family.volumeMeasureOn_eq_metric] at hh
  exact hh

theorem volume_rescaled :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Ico 0 T, 1/2 ≤ t →
      ∀ Q : ℝ, ∀ hQ : 0 < Q, 1 ≤ Q →
      ∀ r : ℝ, 0 < r → r ≤ 1/2 →
      (∀ u ∈ Icc 0 t, ∀ x, r^2 * rmNorm (P.S.metric u) x ≤ Q) →
      VolumeAt (scaleMetric Q hQ (P.S.metric t)) κ r := by
  obtain ⟨κ,hκ,h⟩ := volume P
  refine ⟨κ,hκ,?_⟩
  intro t ht ht' Q hQ hQ' r hr hr' hb x
  have hs := Real.sqrt_pos.mpr hQ
  have hr₀ := div_pos hr hs
  have h1 : 1 ≤ Real.sqrt Q := by simpa using Real.sqrt_le_sqrt hQ'
  have h2 : r / Real.sqrt Q ≤ 1/2 := (div_le_self hr.le h1).trans hr'
  have hn := h t ht _ hr₀ (by linarith) (by nlinarith) (by
    intro u hu y
    rw [div_pow,Real.sq_sqrt hQ.le,div_mul_eq_mul_div,div_le_iff₀ hQ,one_mul]
    exact hb u hu y) x
  have hv := (scale_volume_test _ hQ x _ _).mpr hn
  rw [mul_div_cancel₀ _ hs.ne'] at hv
  exact hv

end Forward

end Paper
end AncientKRF
end
