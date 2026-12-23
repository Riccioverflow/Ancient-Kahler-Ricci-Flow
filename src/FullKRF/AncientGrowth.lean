import FullKRF.ModelMinimum
import FullKRF.ModelEntry

/-! # Excluding Euclidean volume growth for the normalized ancient limit -/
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

open Factor Product Whole MeasureTheory
set_option maxHeartbeats 2000000

theorem no_compact_growth [CompactSpace M] (p : M) (hn : 0 < n) (hκ : 0 < κ)
    (h : ∀ r : ℝ, 0 < r → ENNReal.ofReal κ * (ENNReal.ofReal r)^n ≤ vol G p r) : False := by
  let μ := riemannianVolumeMeasure (𝓡 n) M G
  let _ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace G
  let r := (μ univ).toReal / κ + 1
  have hr : 1 ≤ r := le_add_of_nonneg_left (by positivity)
  have hp := zero_lt_one.trans_le hr
  have hh := h r hp
  rw [← ENNReal.ofReal_pow hp.le,← ENNReal.ofReal_mul hκ.le] at hh
  have hm : κ * r^n ≤ (μ univ).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ univ)]
    exact hh.trans (measure_mono (subset_univ _))
  have hl : r ≤ r^n := by simpa using pow_le_pow_right₀ hr hn
  have hu := (mul_le_mul_of_nonneg_left hl hκ.le).trans hm
  dsimp only [r] at hu
  rw [mul_add,mul_div_cancel₀ _ hκ.ne',mul_one] at hu
  linarith

variable {m : ℕ}

/-- The compact factor has positive real dimension by scalar normalization.
Only the Euclidean factor contributes powers of the radius at infinity. -/
theorem KahlerPresentation.no_growth (P : KahlerPresentation F J m)
    (hs : ∀ x, F.S.scalar 0 x = 1) (hκ : 0 < κ)
    (h : ∀ p : M, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal κ * (ENNReal.ofReal r)^n ≤ vol (F.S.metric 0) p r) : False := by
  have hd : Module.finrank ℝ (CSpace (m-P.k)) = 2*(m-P.k) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (CSpace (m-P.k)),Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
  have hl := P.lt
  have hk := P.pos hs
  let : NeZero (Module.finrank ℝ (CSpace (m-P.k))) := ⟨by omega⟩
  let x := Classical.arbitrary P.A.X
  let y : CSpace (m-P.k) := 0
  let g := P.A.flow.S.metric 0
  let e := euclideanMetric (E := CSpace (m-P.k))
  refine no_compact_growth (G := g) x (by omega)
    (div_pos hκ (unitVol_pos (2*(m-P.k)))) (fun r hr => ?_)
  have hu := bishop e euclideanMetric_complete
    (fun z v => by unfold e; rw [euclideanMetric_ricciTensor,zero_mul]) y hr
  rw [hd] at hu
  apply cancel_factor hκ (unitVol_pos _) hr _ hu
  refine le_trans ?_ (product_ball g e x y r)
  have he : g.prod e = pullbackMetricCross (F.S.metric 0) P.e := (P.metric 0 le_rfl).symm
  have hn : 2*P.k+2*(m-P.k) = n := by have := P.dim; omega
  rw [he,hn,vol,Comparison.Volume.riemannianBallOf_volume_pullbackMetricCross]
  exact h _ _ hr

theorem KahlerData.no_growth [ConnectedSpace M] (h : KahlerData F J κ)
    (hd : n = 2*m) (hn : 0 < n) (p : M) (hp : F.S.scalar 0 p = 1)
    (hv : ∀ x : M, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal κ * (ENNReal.ofReal r)^n ≤ vol (F.S.metric 0) x r) : False := by
  have hκ := (h.nc 0 le_rfl).1
  by_cases hc : CompactSpace M
  · exact no_compact_growth p hn hκ (hv p)
  let : NoncompactSpace M := not_compactSpace_iff.mp hc
  obtain ⟨P⟩ := h.presentation hd
  exact P.no_growth (fun x => (P.scalar_constant le_rfl x p).trans hp) hκ hv

end Paper
end AncientKRF
end
