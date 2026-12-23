import FullKRF.UnitaryTransfer
import FullKRF.DensityComposition
import DifferentialGeometry.Geometry.Metric.Pullback.CrossVolumeNaturality

/-! # Change of variables for Kähler periods by an orientation-preserving diffeomorphism -/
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
namespace FormPower

variable {d l : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 d) N}
    {K : TangentJ (𝓡 d) N} {f : M → N}

open DifferentialGeometry.Analysis.Integration.Measure
variable {e : M ≃ₘ⟮𝓡 n, 𝓡 d⟯ N}

variable {a : ℕ} {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin a)) Y]
    [IsManifold (𝓡 a) ∞ Y] [T2Space Y] {P : SmoothRiemannianMetric (𝓡 a) Y}
    {L : TangentJ (𝓡 a) Y} {g : N → Y}


/-- Positive signed Jacobian relative to the two complex orientations. -/
def Oriented (k : IsKahler G J) (hn : 2*l = n)
    (H : SmoothRiemannianMetric (𝓡 d) N) (K : TangentJ (𝓡 d) N)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 d⟯ N) : Prop :=
  ∀ x, 0 < density k hn x (pull (n := n) H K e x)

omit [T2Space N] in
theorem Oriented.jacobian {k : IsKahler G J} {hn : 2*l = n}
    (ho : Oriented k hn H K e) (h : IsKahler H K) (hd : 2*l = d) (x : M) :
    density k hn x (pull (n := n) H K e x) =
      riemannianVolumeDensity G (pullbackMetricCross H e) x := by
  obtain ⟨L,hL,hD⟩ := density_as_det k h hn hd e x
  have hp := ho x
  rw [hD] at hp
  have hx := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
  rw [hD,riemannianVolumeDensity_apply_of_mem_chart_source G _ x hx,
    VolumeDensity.chartDensity_eq_abs_det_mul_of_inner_eq G _ x x hx L hL,
    abs_of_pos hp,mul_div_cancel_right₀ _ (Chart.chartDensity_pos G x hx).ne']


open MeasureTheory
local instance domMeasure : MeasurableSpace M := borel M
local instance domBorel : BorelSpace M := ⟨rfl⟩
local instance tgtMeasure : MeasurableSpace N := borel N
local instance tgtBorel : BorelSpace N := ⟨rfl⟩
variable [SigmaCompactSpace N]

omit [T2Space Y] in
theorem Oriented.period_comp {k : IsKahler G J} {hn : 2*l = n}
    (ho : Oriented k hn H K e) (h : IsKahler H K) (hd : 2*l = d)
    (P : SmoothRiemannianMetric (𝓡 a) Y) (L : TangentJ (𝓡 a) Y)
    (hg : ContMDiff (𝓡 d) (𝓡 a) ∞ g) :
    period k hn P L (g ∘ e) = period h hd P L g := by
  let R := fun z => density h hd z (pull (n := d) P L g z)
  have hm := Metric.Pullback.volumeMeasurePreserving_pullbackMetricCross H e
  have he := hm.integral_comp e.toHomeomorph.measurableEmbedding R
  rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul G] at he
  refine Eq.trans ?_ he
  unfold period
  apply integral_congr_ae
  filter_upwards with x
  rw [density_comp k h hn hd P L e.contMDiff hg,ho.jacobian h hd,smul_eq_mul]

end FormPower

end Paper
end AncientKRF
end
