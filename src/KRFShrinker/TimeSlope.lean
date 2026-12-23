import KRFShrinker.SpaceSlope

/-! # A scale-independent Lipschitz estimate in the backward time ratio -/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.Reduced
set_option maxHeartbeats 1400000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ b T : ℝ}
  [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]

open Harnack.Height
variable {K D r u : ℝ}

private theorem length_time_ordered (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hc : TimeCorrection F D) (ht : 0 < T) (p x : M)
    (hr : r ∈ Icc (1/2 : ℝ) 2) (hu : u ∈ Icc (1/2 : ℝ) 2) (hru : r < u) :
    |redLength F.S 0 p x (T*r) - redLength F.S 0 p x (T*u)| ≤
      16 * (redLength F.S 0 p x (T*r) + redLength F.S 0 p x (T*u) + D + K^2) * (u-r) := by
  have htr := mul_pos ht (show 0 < r by linarith only [hr.1])
  have htu := mul_pos ht (show 0 < u by linarith only [hu.1])
  have hr0 := terminal_nonneg h htr p x
  have hu0 := terminal_nonneg h htu p x
  let a := Real.sqrt (T*r)
  let s := Real.sqrt (T*u)
  have ha0 : 0 < a := Real.sqrt_pos.mpr htr
  have hs : 0 < s := Real.sqrt_pos.mpr htu
  have ea : a^2 = T*r := Real.sq_sqrt htr.le
  have es : s^2 = T*u := Real.sq_sqrt htu.le
  have has : a < s := Real.sqrt_lt_sqrt htr.le (mul_lt_mul_of_pos_left hru ht)
  have ha : s/2 ≤ a := by
    have h0 : u ≤ 4*r := by linarith only [hr.1,hu.2]
    nlinarith only [mul_le_mul_of_nonneg_left h0 ht.le,ha0,hs,ea,es]
  let δ := (s-a)/s
  have he : s-a = δ*s := (div_mul_cancel₀ _ hs.ne').symm
  have hd : 0 ≤ δ := div_nonneg (sub_nonneg.mpr has.le) hs.le
  have hd' : δ ≤ 2*(u-r) := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hs)).mp
    calc
      δ*s^2 = (s-a)*s := by rw [he]; ring
      _ ≤ s^2-a^2 := by linarith only [mul_nonneg (sub_nonneg.mpr has.le) ha0.le]
      _ ≤ 2*(u-r)*s^2 := by
        rw [ea,es]
        have hmul := mul_le_mul_of_nonneg_right
          (show 1 ≤ 2*u by linarith only [hu.1]) (mul_pos ht (sub_pos.mpr hru)).le
        linarith only [hmul]
  have h1 := length_earlier h hc hs ha has.le he p x
  have h2 := length_join h k hs ha has he p x x
  rw [ea,es] at h1 h2
  rw [radius,riemannianEDistOf_self,ENNReal.toReal_zero,zero_div,zero_pow (by decide : 2 ≠ 0),
    zero_div,zero_add] at h2
  let C := redLength F.S 0 p x (T*r) + redLength F.S 0 p x (T*u) + D + K^2
  have hc0 : 0 ≤ C := by unfold C; linarith only [hr0,hu0,hc.1,sq_nonneg K]
  have h3 : 8*δ*C ≤ 16*C*(u-r) := by
    linarith only [mul_le_mul_of_nonneg_right hd' hc0]
  apply le_trans _ h3
  apply abs_le.mpr
  unfold C
  constructor
  · linarith only [h2,mul_nonneg hr0 hd,mul_nonneg hu0 hd,mul_nonneg hc.1 hd,mul_nonneg (sq_nonneg K) hd]
  · linarith only [h1,mul_nonneg hr0 hd,mul_nonneg (sq_nonneg K) hd]

theorem length_time_slope (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hc : TimeCorrection F D) (ht : 0 < T) (p x : M)
    (hr : r ∈ Icc (1/2 : ℝ) 2) (hu : u ∈ Icc (1/2 : ℝ) 2) :
    |redLength F.S 0 p x (T*r) - redLength F.S 0 p x (T*u)| ≤
      16 * (redLength F.S 0 p x (T*r) + redLength F.S 0 p x (T*u) + D + K^2) * |r-u| := by
  rcases lt_trichotomy r u with hru|rfl|hur
  · rw [abs_of_neg (sub_neg.mpr hru),neg_sub]
    exact length_time_ordered h k hc ht p x hr hu hru
  · simp
  · rw [abs_sub_comm (redLength _ _ _ _ _),add_comm (redLength _ _ _ _ _) (redLength _ _ _ _ _),
      abs_of_pos (sub_pos.mpr hur)]
    exact length_time_ordered h k hc ht p x hu hr hur

end AncientKRF.Reduced
end
