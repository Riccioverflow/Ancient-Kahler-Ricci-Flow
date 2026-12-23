import KRFSpacetime.TimeModulus

/-! # Joint control on a fixed window of backward time ratios -/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.Reduced
set_option maxHeartbeats 1300000

/-- Distance comparison constant for time ratios between 1/2 and 2. -/
def windowFactor (K : ℝ) : ℝ := 2 * Real.exp (8*K^2)

theorem windowFactor_pos (K : ℝ) : 0 < windowFactor K := by
  unfold windowFactor
  positivity

theorem roots_comparable {T r : ℝ} (hT : 0 < T) (hr : r ∈ Icc (1/2 : ℝ) 2) :
    Real.sqrt (T*r)/2 ≤ Real.sqrt T ∧ Real.sqrt T ≤ 2*Real.sqrt (T*r) := by
  have hu : 0 < r := by linarith only [hr.1]
  have hx := Real.sqrt_nonneg T
  have hy := Real.sqrt_nonneg (T*r)
  have h1 := Real.sq_sqrt hT.le
  have h2 := Real.sq_sqrt (mul_pos hT hu).le
  constructor
  · nlinarith only [hx,hy,h1,h2,hT,mul_le_mul_of_nonneg_left hr.2 hT.le]
  · nlinarith only [hx,hy,h1,h2,hT,mul_le_mul_of_nonneg_left hr.1 hT.le]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ b K T : ℝ} {γ : ℝ → M}

open Harnack.Height
variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] {s t δ : ℝ}

omit [NeZero (Module.finrank ℝ E)] in
theorem window_distance (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (hT : 0 < T) {r : ℝ} (hr : r ∈ Icc (1/2 : ℝ) 2)
    (hu : 0 < T*r) (x y : M) :
    (riemannianEDistOf (slice F b hu) x y).toReal ≤
      windowFactor K * (riemannianEDistOf (slice F b hT) x y).toReal := by
  obtain ⟨ha,hs⟩ := roots_comparable hT hr
  have ht := Real.sqrt_pos.mpr hu
  have hd : 0 ≤ radius F.S x (b-T) y := ENNReal.toReal_nonneg
  have hbnd : radius F.S x (b-T*r) y ≤ Real.exp (8*K^2) * radius F.S x (b-T) y := by
    rcases le_total (T*r) T with hle | hle
    · exact (Propagation.distance_mono h x y (sub_le_sub_left hle b)
        ((sub_le_self b hu.le).trans hb)).trans
        (le_mul_of_one_le_left hd (Real.one_le_exp (by positivity)))
    let d := (Real.sqrt (T*r) - Real.sqrt T) / Real.sqrt (T*r)
    have ed : Real.sqrt (T*r) - Real.sqrt T = d * Real.sqrt (T*r) :=
      (div_mul_cancel₀ _ ht.ne').symm
    have hdl : d ≤ 1 := (div_le_iff₀ ht).mpr (by linarith [Real.sqrt_nonneg T])
    have hdist := short_distortion h k hb ht ha (Real.sqrt_le_sqrt hle) ed x y
    rw [Real.sq_sqrt hu.le,Real.sq_sqrt hT.le] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hdl)) hd)
  rw [slice_radius,slice_radius,windowFactor,← mul_div_assoc,
    div_le_div_iff₀ ht (Real.sqrt_pos.mpr hT)]
  refine (mul_le_mul_of_nonneg_right hbnd (Real.sqrt_nonneg T)).trans ?_
  exact (mul_le_mul_of_nonneg_left hs (mul_nonneg (Real.exp_pos _).le hd)).trans_eq (by ring)

omit [NeZero (Module.finrank ℝ E)] in
/-- Uniform zeroth-order control using only the distance in the reference slice. -/
theorem window_bound (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (hT : 0 < T) (p y : M) {R r : ℝ}
    (hy : (riemannianEDistOf (slice F b hT) p y).toReal ≤ R)
    (hr : r ∈ Icc (1/2 : ℝ) 2) :
    |redLength F.S b p y (T*r)| ≤ K^2 + (windowFactor K * R)^2/4 := by
  have hu := mul_pos hT (show 0 < r by linarith only [hr.1])
  have hn := (div_nonneg (sq_nonneg _) (by positivity)).trans (distance_lower h hb hu p y)
  rw [abs_of_nonneg hn]
  have hd := (window_distance h k hb hT hr hu p y).trans
    (mul_le_mul_of_nonneg_left hy (windowFactor_pos K).le)
  exact (normalized_upper h k hb hu p y).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (pow_le_pow_left₀ ENNReal.toReal_nonneg hd 2)
      (by norm_num)))

/-- One modulus for time and space at all scales, measured in the reference metric. -/
theorem joint_modulus (h : F.KappaSolution J κ) (k : Propagation.Cap F K) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > (0:ℝ), ∀ b ≤ (0:ℝ), ∀ (T : ℝ) (ht : 0 < T) (p x y : M),
      ∀ r ∈ Icc (1/2 : ℝ) 2, ∀ u ∈ Icc (1/2 : ℝ) 2,
      (riemannianEDistOf (slice F b ht) p x).toReal ≤ R →
      (riemannianEDistOf (slice F b ht) p y).toReal ≤ R →
      |r-u| ≤ d → (riemannianEDistOf (slice F b ht) x y).toReal ≤ d →
      dist (redLength F.S b p x (T*r)) (redLength F.S b p y (T*u)) < ε := by
  let A := K^2+(windowFactor K * R)^2/4
  obtain ⟨s,hs,htime⟩ := time_modulus h k A (half_pos hε)
  obtain ⟨m,hm,hspace⟩ := modulus h k A (half_pos hε)
  have hp := windowFactor_pos K
  refine ⟨min s (m/windowFactor K),lt_min hs (div_pos hm hp),?_⟩
  intro b hb T ht p x y r hr u hu hx hy he hd
  have hxu := (le_abs_self _).trans (window_bound h k hb ht p x hx hu)
  have hxr := (le_abs_self _).trans (window_bound h k hb ht p x hx hr)
  have hyu := (le_abs_self _).trans (window_bound h k hb ht p y hy hu)
  have h1 := htime b hb T ht p x r hr.1 u hu.1 hxr hxu (le_min_iff.mp he).1
  have htu := mul_pos ht (show 0 < u by linarith only [hu.1])
  have h2 := hspace b hb _ htu p x y hxu hyu
    ((window_distance h k hb ht hu htu x y).trans ((le_div_iff₀' hp).mp (le_min_iff.mp hd).2))
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))

end AncientKRF.Reduced
end
