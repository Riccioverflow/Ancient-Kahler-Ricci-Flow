import FullKRF.FundamentalAtlas
import FullKRF.RealFiberDistance

/-! # Chart radii at the scale of Remark 2.8 and the proof of Lemma 2.13 -/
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

theorem InRealModuli.two_le (h : InRealModuli G κ) : 2 ≤ n := by
  obtain ⟨x,v,w,z,u,hn⟩ := h.nonflat
  by_contra! he
  apply hn
  have hz := metricRm04At_eq_zero_of_finrank_le_one G
    (by rw [finrank_euclideanSpace_fin]; omega) x
  change -metricRm04At G x (vec4 (I := 𝓡 n) v w z u) = 0
  rw [hz]
  exact neg_zero

theorem fiber_scale {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt (2*((n:ℝ)-1)) * Real.pi < (n:ℝ)^10 := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hs : Real.sqrt (2*((n:ℝ)-1)) ≤ n :=
    (Real.sqrt_le_iff).mpr ⟨hp.le,by nlinarith [sq_nonneg ((n:ℝ)-1)]⟩
  have hb : Real.pi < (n:ℝ)^9 := by
    have h₂ : (2:ℝ)^9 ≤ (n:ℝ)^9 := pow_le_pow_left₀ (by norm_num) h _
    linarith [Real.pi_lt_four]
  calc
    _ ≤ (n:ℝ) * Real.pi := mul_le_mul_of_nonneg_right hs Real.pi_pos.le
    _ < (n:ℝ) * (n:ℝ)^9 := mul_lt_mul_of_pos_left hb hp
    _ = _ := by ring

theorem remark_2_8_scale [ConnectedSpace M] (h : InRealModuli G κ) (P : RealPresentation G) :
    ∃ (p : ℕ → P.V) (r : ℕ → ℝ),
      (∀ i, r i ∈ Icc ((n:ℝ)^10) ((chartScale n κ)⁻¹ * (n:ℝ)^10) ∧
        P.FundamentalChart (p i) (r i)) ∧
      (⋃ i, P.chart (p i) (r i)) = univ := by
  have hs := (chartScale_bounds n κ).1
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := h.two_le; omega)
  obtain ⟨p,r,ha,hc⟩ := lemma_2_7 h P
    (R := (chartScale n κ)⁻¹ * (n:ℝ)^10) (by positivity)
  rw [mul_inv_cancel_left₀ hs.ne'] at ha
  exact ⟨p,r,ha,hc⟩

attribute [local instance] RealPresentation.finite
namespace RealPresentation
variable (P : RealPresentation G) {p : P.V} {r : ℝ} {x : M}

omit [SigmaCompactSpace M] [T2Space M] in
theorem chart_small (hn : (n:ℝ)^10 ≤ r) (hd : 2 ≤ n) (hx : x ∈ P.chart p r) :
    P.chart p r ⊆ riemannianBallOf G x (3*r) := by
  intro y hy
  have h₁ : dist (P.bundleMap x) (P.pr p) < r := hx
  have h₂ : dist (P.pr p) (P.bundleMap y) < r := by rw [dist_comm]; exact hy
  obtain ⟨w,hw,he⟩ := P.submetry x (P.bundleMap y)
  have hf := remark_2_8 P w y hw
  have hs := fiber_scale hd
  change riemannianEDistOf G x y < ENNReal.ofReal (3*r)
  refine (riemannianEDistOf_triangle G x w y).trans_lt ?_
  rw [he,edist_dist]
  refine (add_le_add (le_refl _) hf).trans_lt ?_
  rw [← ENNReal.ofReal_add dist_nonneg (by positivity)]
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
  linarith [dist_triangle (P.bundleMap x) (P.pr p) (P.bundleMap y)]

omit [SigmaCompactSpace M] [T2Space M] in
theorem chart_large (hx : x ∈ P.chart p r) :
    riemannianBallOf G x (99*r) ⊆ P.chart p (100*r) := by
  intro y hy
  have h₁ : dist (P.bundleMap x) (P.pr p) < r := hx
  have h₂ := (P.base_le y x).trans_lt (by
    rw [riemannianEDistOf_comm]
    exact (show riemannianEDistOf G x y < ENNReal.ofReal (99*r) from hy))
  rw [edist_dist] at h₂
  have h₃ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp h₂
  change dist (P.bundleMap y) (P.pr p) < 100*r
  linarith [dist_triangle (P.bundleMap y) (P.bundleMap x) (P.pr p)]

end RealPresentation

end Paper
end AncientKRF
end
