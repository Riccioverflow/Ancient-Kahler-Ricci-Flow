import FullKRF.RealData
import KRFCover.Packing
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialGrowth
import DifferentialGeometry.Geometry.Metric.RicciSoliton.UniversalCover

/-! # Potential minima and a uniform test ball for Lemma 2.4 -/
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
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison.Volume
open Factor
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

theorem RicciShrinker.dg (h : RicciShrinker G f) :
    normalizedGradientRicciSoliton G f := ⟨h.complete,h.equation,h.normalized⟩

def testRadius (n : ℕ) : ℝ := 1 / (n + 2 : ℝ)

def orbitRadius (n : ℕ) : ℝ := 6 * (n + 1 : ℝ)

theorem testRadius_pos (n : ℕ) : 0 < testRadius n := by unfold testRadius; positivity
theorem orbitRadius_pos (n : ℕ) : 0 < orbitRadius n := by unfold orbitRadius; positivity

private theorem root_le (n : ℕ) : Real.sqrt (2*(n:ℝ)) ≤ (n:ℝ)+1 := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith [sq_nonneg (n:ℝ)]⟩

variable [ConnectedSpace M] {x : M}

theorem RicciShrinker.test_ball (h : RicciShrinker G f)
    (hx : IsMinOn (⇑f) univ x) (y : M) (hy : y ∈ riemannianBallOf G x (testRadius n)) :
    metricScalarAt G y ≤ 1 / testRadius n ^ 2 := by
  have hu := normalizedGradientRicciSoliton_potential_le_sq_distance_of_isMinOn h.dg hx y
  rw [finrank_euclideanSpace_fin] at hu
  have hr : metricScalarAt G y ≤ f y := (h.normalized y) ▸
    le_add_of_nonneg_right (metric_inner_self_nonneg _ _ _)
  apply hr.trans
  apply hu.trans
  have hy' := (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top G x y)).mp
    (show riemannianEDistOf G x y < ENNReal.ofReal (testRadius n) from hy)
  have ht : testRadius n ≤ 1 := by
    unfold testRadius
    exact div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have he : 1 / testRadius n ^ 2 = ((n:ℝ)+2)^2 := by
    simp only [testRadius,one_div,inv_pow,inv_inv]
  rw [he]
  have hh : (riemannianEDistOf G x y).toReal + Real.sqrt (2*(n:ℝ)) ≤ n + 2 := by
    linarith only [hy',ht,root_le n]
  have hd := pow_le_pow_left₀ (add_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)) hh 2
  linarith only [hd,sq_nonneg ((n:ℝ)+2)]

theorem RicciShrinker.lower_volume (h : RicciShrinker G f)
    (hx : IsMinOn (⇑f) univ x) (nc : SliceNoncollapsed G κ) :
    ENNReal.ofReal κ * (ENNReal.ofReal (testRadius n)) ^ n ≤ vol G x (testRadius n) := by
  simpa only [vol,finrank_euclideanSpace_fin] using
    nc.2 x _ (testRadius_pos n) (h.test_ball hx)

theorem RicciShrinker.minima_close [NeZero n] (h : RicciShrinker G f)
    (hx : IsMinOn (⇑f) univ x) (y : M) (hy : f y = f x) :
    y ∈ riemannianBallOf G x (orbitRadius n) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hu := normalizedGradientRicciSoliton_sq_distance_le_potential_of_isMinOn h.dg hx y
  have hl := normalizedGradientRicciSoliton_potential_le_finrank_div_two_of_isLocalMin
    h.dg (hx.isLocalMin univ_mem)
  rw [finrank_euclideanSpace_fin,hy] at hu
  rw [finrank_euclideanSpace_fin] at hl
  have hd : (max ((riemannianEDistOf G x y).toReal - 5 * (n:ℝ)) 0)^2 ≤ 2*n :=
    by linarith only [hu,hl]
  have he := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq (le_max_right _ _)] at he
  apply (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top G x y)).mpr
  unfold orbitRadius
  linarith only [(le_max_left _ _).trans he,root_le n]

end Paper
end AncientKRF
end
