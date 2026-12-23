import FullKRF.RealModulus
import FullKRF.RealGeometry
import FullKRF.RealDetect

/-! # Joint modulus for reduced lengths on a fixed window of scales
Adapted from H03-continue KRFSpacetime.{TimeCost,TimeModulus,Window}.
-/

noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.RealReduced
open AncientKRF.Reduced
set_option maxHeartbeats 1700000

/-- Kinetic energy of the new tail, allowing either time ordering. -/
theorem time_energy {s t a δ K x r A : ℝ}
    (hat : a < t) (hsa : s - a ≤ (1 + δ) * (t - a))
    (hA : 0 ≤ A) (hx : x^2 ≤ (s - a) * (2*A))
    (hr : r ≤ Real.exp (8*K^2*δ)*x) (hr0 : 0 ≤ r) :
    r^2 / (2*(t-a)) ≤ factor K δ * A := by
  have hx' := hx.trans (mul_le_mul_of_nonneg_right hsa (by positivity))
  rw [div_le_iff₀ (by linarith only [hat] : 0 < 2*(t-a))]
  refine (pow_le_pow_left₀ hr0 hr 2).trans ?_
  rw [mul_pow, factor]
  exact (mul_le_mul_of_nonneg_left hx' (sq_nonneg (Real.exp (8*K^2*δ)))).trans_eq (by ring)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {κ b K T : ℝ} {γ : ℝ → M}

open Harnack.Height
variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] {s t δ : ℝ}

/-- The comparison keeps the pole and spatial endpoint fixed. -/
theorem action_time (h : RealControl F) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (ht : 0 < t) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hst : |s-t| ≤ δ^2*t) (hγ : ContMDiff 𝓘(ℝ,ℝ) I 1 γ) :
    lCost F.S b (γ 0) (γ s) (t^2) ≤
      factor K δ * lRegularizedAction F.S b γ 0 s + 8*K^2*(δ*t) := by
  let a := t-δ*t
  have ha : t/2 ≤ a := (split_end ht hd hd').1
  have hat : a < t := (split_end ht hd hd').2
  have ha0 := (half_pos ht).le.trans ha
  have he : t-a = δ*t := sub_sub_cancel _ _
  have hh : δ^2*t ≤ δ*t :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hd,hd']) ht.le
  have has : a ≤ s := by linarith only [he,hh,(abs_le.mp hst).1]
  have hsa : s - a ≤ (1+δ)*(t-a) := by
    rw [he]
    linarith only [he,(abs_le.mp hst).2]
  have hr := short_distortion h k hb ht ha hat.le he (γ a) (γ s)
  have hm := time_energy hat hsa (action_nonneg h hb γ has)
    (tail_distance h hb hγ ha0 has) hr ENNReal.toReal_nonneg
  have hp := le_mul_of_one_le_left (action_nonneg h hb γ ha0)
    (factor_ge (K := K) hd.le)
  have hj := replace_tail h k hb ht ha hat hγ (γ s)
  have hadd := lRegularizedAction_add F.S b γ 0 a s (integrable F hb hγ 0 a)
    (integrable F hb hγ a s)
  rw [← hadd]
  have herr : 8*K^2*(t-a) = 8*K^2*(δ*t) := by rw [he]
  linarith only [hj,hm,hp,herr]

/-- Pass to the infimum using smooth competitors, without requiring a minimizer. -/
theorem cost_time (h : RealControl F) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (hs : 0 < s) (ht : 0 < t) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hst : |s-t| ≤ δ^2*t) (p y : M) :
    lCost F.S b p y (t^2) ≤
      factor K δ * lCost F.S b p y (s^2) + 8*K^2*(δ*t) := by
  have hp : 0 < factor K δ := zero_lt_one.trans_le (factor_ge hd.le)
  by_contra! hbad
  have hcut : lCost F.S b p y (s^2) <
      (lCost F.S b p y (t^2) - 8*K^2*(δ*t)) / factor K δ :=
    (lt_div_iff₀' hp).mpr (by linarith only [hbad])
  obtain ⟨γ,hγ,h0,hy,hlt⟩ :=
    exists_lRegularizedAction_lt_of_lCost_lt_of_preconnected F.S b p y _ (sq_pos_of_pos hs) _ hcut
  rw [Real.sqrt_sq hs.le] at hy hlt
  have hq := action_time h k hb ht hd hd' hst hγ
  rw [h0,hy] at hq
  linarith only [hq,(lt_div_iff₀' hp).mp hlt]

end AncientKRF.RealReduced
end

noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.RealReduced
open AncientKRF.Reduced
set_option maxHeartbeats 1700000

def timeFactor (K δ : ℝ) := factor K δ * (1 + δ)

theorem timeFactor_ge {K δ : ℝ} (hd : 0 ≤ δ) : 1 ≤ timeFactor K δ :=
  one_le_mul_of_one_le_of_one_le (factor_ge hd) (le_add_of_nonneg_right hd)

theorem small_timeFactor (K B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), δ ≤ 1/2 ∧ (timeFactor K δ-1)*B+4*K^2*δ < ε := by
  let f := fun δ : ℝ => (timeFactor K δ-1)*B+4*K^2*δ
  have hc : Continuous f := by unfold f timeFactor factor; fun_prop
  have hz : f 0 < ε := by simpa [f,timeFactor,factor] using hε
  have he : ∀ᶠ d in 𝓝[>] (0:ℝ), f d < ε :=
    ((hc.tendsto 0).eventually (Iio_mem_nhds hz)).filter_mono nhdsWithin_le_nhds
  have hl : ∀ᶠ d in 𝓝[>] (0:ℝ), d < 1/2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have hp : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨δ,hd,h1,h2⟩ := (hp.and (hl.and he)).exists
  exact ⟨δ,hd,h1.le,h2⟩

theorem root_close {T r u δ : ℝ} (hT : 0 < T) (hr : 0 < r) (hu : 1/2 ≤ u)
    (he : |r-u| ≤ δ^2/2) :
    |Real.sqrt (T*r) - Real.sqrt (T*u)| ≤ δ^2 * Real.sqrt (T*u) := by
  have hu' : 0 < u := by linarith
  have hp := Real.sqrt_pos.mpr (mul_pos hT hu')
  have hn := Real.sqrt_nonneg (T*r)
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    _ ≤ |Real.sqrt (T*r) - Real.sqrt (T*u)| *
        (Real.sqrt (T*r) + Real.sqrt (T*u)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn) (abs_nonneg _)
    _ = T * |r-u| := by
      rw [← abs_of_nonneg (add_nonneg hn hp.le), ← abs_mul,
        mul_comm (_ - _) (_ + _), ← sq_sub_sq, Real.sq_sqrt (mul_pos hT hr).le,
        Real.sq_sqrt (mul_pos hT hu').le,
        ← mul_sub, abs_mul, abs_of_pos hT]
    _ ≤ T * (δ^2*u) := mul_le_mul_of_nonneg_left
      (he.trans (by linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg δ)])) hT.le
    _ = _ := by rw [mul_assoc (δ^2), ← sq, Real.sq_sqrt (mul_pos hT hu').le]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {κ b K T : ℝ} {γ : ℝ → M}

open Harnack.Height
variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] {s t δ : ℝ}

theorem length_time (h : RealControl F) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (hs : 0 < s) (ht : 0 < t) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hst : |s-t| ≤ δ^2*t) (p y : M) :
    redLength F.S b p y (t^2) ≤
      timeFactor K δ * redLength F.S b p y (s^2) + 4*K^2*δ := by
  have hst' : s ≤ (1+δ)*t := by
    have hh : δ^2*t ≤ δ*t :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hd,hd']) ht.le
    linarith only [hh, (abs_le.mp hst).2]
  have hpos : 0 ≤ redLength F.S b p y (s^2) :=
    (div_nonneg (sq_nonneg _) (by positivity)).trans (distance_lower h hb (sq_pos_of_pos hs) p y)
  have hc := cost_time h k hb hs ht hd hd' hst p y
  have eid : lCost F.S b p y (s^2) = redLength F.S b p y (s^2) * (2*s) := by
    rw [redLength, Real.sqrt_sq hs.le, div_mul_cancel₀ _ (by positivity)]
  rw [eid] at hc
  have hmul := mul_le_mul_of_nonneg_left hst'
    (mul_nonneg (zero_le_one.trans (factor_ge (K := K) hd.le)) hpos)
  rw [redLength,Real.sqrt_sq ht.le,div_le_iff₀ (by positivity),timeFactor]
  linarith only [hc,hmul]

/-- Uniform modulus in backward time for endpoints in a common sublevel.
It is enough that the smaller time ratio be at least one half. -/
theorem time_modulus (h : RealControl F) (k : Propagation.Cap F K) (B : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ b ≤ (0:ℝ), ∀ T > (0:ℝ), ∀ (p y : M),
      ∀ r ≥ (1/2 : ℝ), ∀ u ≥ (1/2 : ℝ),
      redLength F.S b p y (T*r) ≤ B → redLength F.S b p y (T*u) ≤ B →
      |r-u| ≤ η → dist (redLength F.S b p y (T*r)) (redLength F.S b p y (T*u)) < ε := by
  obtain ⟨δ,hd,hle,herr⟩ := small_timeFactor K B hε
  refine ⟨δ^2/2,by positivity,?_⟩
  intro b hb T hT p y r hr u hu h1 h2 he
  have oneSide (v w : ℝ) (hv : 1/2 ≤ v) (hw : 1/2 ≤ w)
      (hbnd : redLength F.S b p y (T*v) ≤ B) (hc : |v-w| ≤ δ^2/2) :
      redLength F.S b p y (T*w) - redLength F.S b p y (T*v) < ε := by
    have hv' : 0 < v := by linarith
    have hw' : 0 < w := by linarith
    have ht := length_time h k hb (Real.sqrt_pos.mpr (mul_pos hT hv'))
      (Real.sqrt_pos.mpr (mul_pos hT hw')) hd hle (root_close hT hv' hw hc) p y
    rw [Real.sq_sqrt (mul_pos hT hv').le,Real.sq_sqrt (mul_pos hT hw').le] at ht
    have hmul := mul_le_mul_of_nonneg_left hbnd
      (sub_nonneg.mpr (timeFactor_ge (K := K) hd.le))
    linarith only [ht,hmul,herr]
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [oneSide r u hr hu h1 he],
    oneSide u r hu hr h2 (by rwa [abs_sub_comm])⟩

end AncientKRF.RealReduced
end

noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.RealReduced
open AncientKRF.Reduced
set_option maxHeartbeats 1700000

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
  {F : AncientFlow I M} {κ b K T : ℝ} {γ : ℝ → M}

open Harnack.Height
variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] {s t δ : ℝ}

omit [NeZero (Module.finrank ℝ E)] in
theorem window_distance (h : RealControl F) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (hT : 0 < T) {r : ℝ} (hr : r ∈ Icc (1/2 : ℝ) 2)
    (hu : 0 < T*r) (x y : M) :
    (riemannianEDistOf (slice F b hu) x y).toReal ≤
      windowFactor K * (riemannianEDistOf (slice F b hT) x y).toReal := by
  obtain ⟨ha,hs⟩ := roots_comparable hT hr
  have ht := Real.sqrt_pos.mpr hu
  have hd : 0 ≤ radius F.S x (b-T) y := ENNReal.toReal_nonneg
  have hbnd : radius F.S x (b-T*r) y ≤ Real.exp (8*K^2) * radius F.S x (b-T) y := by
    rcases le_total (T*r) T with hle | hle
    · exact (RealPropagation.distance_mono_real h.nonneg x y (sub_le_sub_left hle b)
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
theorem window_bound (h : RealControl F) (k : Propagation.Cap F K)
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
theorem joint_modulus (h : RealControl F) (k : Propagation.Cap F K) (R : ℝ)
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

end AncientKRF.RealReduced
end
