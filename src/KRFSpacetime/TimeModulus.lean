import KRFSpacetime.TimeCost

/-! # Time equicontinuity on bounded sublevels for a fixed pole

The constants work for every scale T > 0 and every pole time b ≤ 0.
The window straddles τ = 1, corresponding to the marked slice at s = -1.
-/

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
  {F : AncientFlow I M} {J : TangentJ I M} {κ b K T : ℝ} {γ : ℝ → M}

open Harnack.Height
variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] {s t δ : ℝ}

theorem length_time (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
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
theorem time_modulus (h : F.KappaSolution J κ) (k : Propagation.Cap F K) (B : ℝ)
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

end AncientKRF.Reduced
end
