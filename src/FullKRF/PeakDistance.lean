import FullKRF.LocalCompare
import FullKRF.LocalScale
import FullKRF.LocalPeak

/-! # Keeping the rescaled terminal ball in the controlled spatial region -/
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


namespace UnitFlow
variable [ConnectedSpace M] {L : ℝ}
variable (h : UnitFlow S J p D κ)
include h

/-- Distance distortion gives a bound on one fixed ball over the entire
backward window. The curvature estimate at the spatial maximum itself
initially controls moving balls only. -/
theorem peak_distance (hn : 2 ≤ n) (ha : -D ≤ a) (P : LocalPeak S p x a t Q L)
    (hbig : margin n i ^ 2 < (t-a)*Q*L^2)
    (hs : s ∈ Icc (t-((i:ℝ)+2)/Q) t)
    (hy : y ∈ riemannianClosedBallOf (S.metric t) x (i/Real.sqrt Q)) :
    capDist S p s y ≤ 3/8-L/2 := by
  have hp := P.gap
  have hq := P.pos
  have hc := P.center
  have hn₀ := cap_nonneg S p t x
  have hx : capDist S p t x < 1/2 := by linarith
  have hl : L ≤ 1 := by linarith
  have ht : t-a ≤ 1 := by linarith [P.right,h.short]
  obtain ⟨hu,hr,hr',hw⟩ := peak_scale hn hq hp hl ht hbig
  have hk := P.left
  have hs₁ := hs.1
  have hs₂ := hs.2
  let W := 32*(n:ℝ)*Real.sqrt Q
  let f := fun z : ℝ => 3/8-L+L/8+W*(z-(-t))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hW : 0 < W := by unfold W; positivity
  have hf (z : ℝ) (hz : z ∈ Icc (-t) (-s)) : 3/8-L+L/8 ≤ f z ∧ f z ≤ 3/8-L+L/4 := by
    have hh := mul_le_mul_of_nonneg_left
      (show z-(-t) ≤ ((i:ℝ)+2)/Q by linarith [hz.2]) hW.le
    unfold f
    exact ⟨le_add_of_nonneg_right (mul_nonneg hW.le (sub_nonneg.mpr hz.1)),
      by linarith [hh.trans hw]⟩
  have hi : capDist S p (- -t) y < f (-t) := by
    rw [neg_neg]
    have h₁ := cap_step hx (by positivity : 0 ≤ (i:ℝ)/Real.sqrt Q) hy
    unfold f
    linarith
  have hh : capDist S p (- -s) y ≤ f (-s) := by
    apply h.compare hn (neg_nonneg.mpr P.right) (by linarith) (neg_le_neg hs₂) f
      (by unfold f; fun_prop) hi
    intro z hz
    obtain ⟨hz₁,hz₂⟩ := hf z (Ioo_subset_Icc_self hz)
    refine ⟨1/Real.sqrt Q,W,by positivity,by linarith,by linarith,?_,?_,?_⟩
    · simpa only [one_mul,mul_one] using
        (((hasDerivAt_id' z).sub_const (-t)).const_mul W).const_add (3/8-L+L/8)
    · unfold W
      rw [div_div_eq_mul_div,div_one]
      linarith [mul_pos hn' (Real.sqrt_pos.mpr hq)]
    · intro v hv
      rw [div_pow,one_pow,Real.sq_sqrt hq.le,div_div_eq_mul_div,div_one]
      exact P.upper (-z) ⟨by linarith [hz.2],by linarith [hz.1]⟩ v (by linarith)
  rw [neg_neg] at hh
  exact hh.trans ((hf _ ⟨neg_le_neg hs₂,le_rfl⟩).2.trans (by linarith))

end UnitFlow

end Paper
end AncientKRF
end
