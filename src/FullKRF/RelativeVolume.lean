import FullKRF.LocalBishop
import FullKRF.Paper11
import DifferentialGeometry.Geometry.Metric.Ball
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-! # Bishop comparison and recentering under relative compactness in Lemma 3.14 -/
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

open MeasureTheory
variable [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] {r R : ℝ} {p : M}

/-- Exhaust the open ball from within. The sphere at the terminal radius
need not be known to be the boundary of the ball. -/
theorem relative_bishop (hr : 0 < r) (hrR : r ≤ R)
    (hc : IsCompact (closure (riemannianBallOf G p R)))
    (hRic : ∀ y, ∀ v : TangentSpace (𝓡 n) y, 0 ≤ ricciTensor G y v v)
    (hv : ENNReal.ofReal (κ * R ^ n) ≤ Factor.vol G p R) :
    ENNReal.ofReal (κ * r ^ n) ≤ Factor.vol G p r := by
  rcases hrR.eq_or_lt with h|h
  · rwa [h]
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hR := hr.trans h
  obtain ⟨u,hu,hm,ht⟩ := exists_seq_strictMono_tendsto' h
  have hU : riemannianBallOf G p R = ⋃ i, riemannianBallOf G p (u i) := by
    refine Subset.antisymm ?_ (iUnion_subset fun i => riemannianBallOf_mono G p (hm i).2.le)
    intro y hy
    obtain ⟨b,_,hb,hy'⟩ :=
      DifferentialGeometry.Geometry.Metric.exists_lt_radius_of_mem_riemannianBall G p y hy
    obtain ⟨i,hi⟩ := (ht.eventually (lt_mem_nhds hb)).exists
    exact mem_iUnion.mpr ⟨i,riemannianBallOf_mono G p (le_of_lt hi) hy'⟩
  have hmono : Monotone (fun i => riemannianBallOf G p (u i)) :=
    fun _ _ hij => riemannianBallOf_mono G p (hu.monotone hij)
  calc
    _ = ENNReal.ofReal ((r/R) ^ n) * ENNReal.ofReal (κ * R ^ n) := by
      rw [← ENNReal.ofReal_mul (by positivity),mul_left_comm,← mul_pow,div_mul_cancel₀ _ hR.ne']
    _ ≤ ENNReal.ofReal ((r/R) ^ n) * Factor.vol G p R := mul_le_mul_right hv _
    _ ≤ _ := by
      unfold Factor.vol
      rw [hU,hmono.measure_iUnion,ENNReal.mul_iSup]
      refine iSup_le fun i => ?_
      have hii := hm i
      have hc' := hc.of_isClosed_subset
        (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf G p (u i))
        ((riemannianClosedBallOf_subset_riemannianBallOf_of_lt G p hii.2 hR).trans subset_closure)
      have hh := compact_bishop_ratio G p hr hii.1.le hc' (fun y _ => hRic y)
      rw [finrank_euclideanSpace_fin] at hh
      exact le_trans (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left hr.le (hr.trans hii.1) hii.2.le) n)) _) hh

theorem quarter_center (hR : 0 < R)
    (hc : IsCompact (closure (riemannianBallOf G p R)))
    (hRic : ∀ y, ∀ v : TangentSpace (𝓡 n) y, 0 ≤ ricciTensor G y v v)
    (hv : ENNReal.ofReal (κ * R ^ n) ≤ Factor.vol G p R)
    {x : M} (hx : x ∈ riemannianBallOf G p (R/4)) :
    IsCompact (riemannianClosedBallOf G x (R/2)) ∧
    ENNReal.ofReal (κ / 2^n * (R/2) ^ n) ≤ Factor.vol G x (R/2) := by
  change riemannianEDistOf G p x < ENNReal.ofReal (R/4) at hx
  constructor
  · apply hc.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf G x (R/2))
    intro y hy
    apply subset_closure
    exact lt_of_le_of_lt ((riemannianEDistOf_triangle G p x y).trans (add_le_add hx.le hy))
      (by rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_lt_ofReal_iff hR]; linarith)
  · rw [div_mul_eq_mul_div, mul_div_assoc,← div_pow,show R/2/2 = R/4 by ring]
    refine le_trans (relative_bishop (by positivity) (by linarith) hc hRic hv) (measure_mono ?_)
    intro y hy
    rw [riemannianEDistOf_comm] at hx
    have hlt := (riemannianEDistOf_triangle G x p y).trans_lt
      (ENNReal.add_lt_add hx (show riemannianEDistOf G p y < ENNReal.ofReal (R/4) from hy))
    rwa [← ENNReal.ofReal_add (by positivity) (by positivity),show R/4+R/4=R/2 by ring] at hlt

end Paper
end AncientKRF
end
