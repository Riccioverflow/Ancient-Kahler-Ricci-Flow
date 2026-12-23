import KRFShrinker.Retiming
import KRFSpacetime.Window

/-! # Spatial control of the square root of the shifted reduced length

Retiming the initial part costs O(δ) times the shifted reduced length.
Joining the endpoints costs O(d²/δ). Balancing these without a lower bound
on the unshifted length gives a uniform Lipschitz bound in the scaled metric.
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
set_option maxHeartbeats 1400000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ b T : ℝ}
  [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]

open Harnack.Height
variable {K D s a δ : ℝ}

private theorem balance {X Y B d : ℝ} (hx : 0 ≤ X + B) (hd : 0 ≤ d)
    (hb : ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → Y-X ≤ 8*δ*(X+B) + d^2/(4*δ)) :
    Real.sqrt (Y+B) ≤ Real.sqrt (X+B) + 3*d := by
  let r := Real.sqrt (X+B)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = X+B := Real.sq_sqrt hx
  have step (e : ℝ) (he : d < e) : Real.sqrt (Y+B) ≤ r + 3*e := by
    have he0 := hd.trans_lt he
    let δ := e/(2*(r+e))
    have hp : 0 < δ := by unfold δ; positivity
    have hδ : δ ≤ 1/2 := by
      unfold δ
      rw [div_le_iff₀ (by positivity)]
      linarith
    have eq : 2*δ*(r+e) = e := by
      dsimp [δ]
      field_simp
    have h1 := hb δ hp hδ
    rw [← hr2] at h1
    have h2 : d^2/(4*δ) ≤ e*(r+e)/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [pow_le_pow_left₀ hd he.le 2, congrArg (fun t => t*e) eq]
    have h3 : 8*δ*r^2 ≤ 4*e*r := by
      linarith only [congrArg (fun t => t*r) eq, show 0 ≤ δ*e*r by positivity]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [h1,h2,h3,hr2,mul_nonneg he0.le hr,sq_nonneg e]⟩
  by_contra! h
  have h' : r + 3*d < Real.sqrt (Y+B) := h
  obtain ⟨e,he,he'⟩ := exists_between (show d < (Real.sqrt (Y+B)-r)/3 by linarith)
  linarith only [step e he,he']

omit [NeZero (Module.finrank ℝ E)] in
theorem terminal_nonneg (h : F.KappaSolution J κ) (ht : 0 < T) (p x : M) :
    0 ≤ redLength F.S 0 p x T :=
  (div_nonneg (sq_nonneg _) (by positivity)).trans (distance_lower h le_rfl ht p x)

omit [NeZero (Module.finrank ℝ E)] in
theorem length_earlier (h : F.KappaSolution J κ) (hc : TimeCorrection F D)
    (hs : 0 < s) (ha : s/2 ≤ a) (has : a ≤ s)
    (he : s-a = δ*s) (p x : M) :
    redLength F.S 0 p x (a^2) - redLength F.S 0 p x (s^2) ≤
      8*δ*(redLength F.S 0 p x (s^2)+D) := by
  have ha0 := (half_pos hs).trans_le ha
  have hd : 0 ≤ δ := nonneg_of_mul_nonneg_left (he ▸ sub_nonneg.mpr has : 0 ≤ δ*s) hs
  have ht := hc.2 p x _ _ ha0 has
  have hb := add_nonneg (terminal_nonneg h (sq_pos_of_pos hs) p x) hc.1
  have hu : s^2-a^2 ≤ 8*δ*a^2 := by
    calc
      s^2-a^2 = (s-a)*(s+a) := by ring
      _ ≤ (s-a)*(2*s) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr has)
      _ = 2*δ*s^2 := by rw [he]; ring
      _ ≤ 8*δ*a^2 := by
        have hm : s^2 ≤ 4*a^2 := by nlinarith
        linarith only [mul_le_mul_of_nonneg_left hm hd]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos ha0)).mp
  linarith only [ht,mul_le_mul_of_nonneg_right hu hb]

theorem length_join (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hs : 0 < s) (ha : s/2 ≤ a) (has : a < s)
    (he : s-a = δ*s) (p x y : M) :
    redLength F.S 0 p y (s^2) - redLength F.S 0 p x (a^2) ≤
      (radius F.S x (0-s^2) y / s)^2/(4*δ) + 4*K^2*δ := by
  have ha0 := (half_pos hs).trans_le ha
  have hd : 0 < δ := pos_of_mul_pos_left (he ▸ sub_pos.mpr has : 0 < δ*s) hs.le
  have hj := join_tail h k le_rfl hs ha has p x y
  have hc (u : ℝ) (hu : 0 < u) (z : M) :
      lCost F.S 0 p z (u^2) = redLength F.S 0 p z (u^2) * (2*u) := by
    rw [redLength,Real.sqrt_sq hu.le,div_mul_cancel₀ _ (by positivity)]
  have hp := terminal_nonneg h (sq_pos_of_pos ha0) p x
  have hq : (radius F.S x (0-s^2) y)^2 / (2*(δ*s)) =
      ((radius F.S x (0-s^2) y/s)^2/(4*δ))*(2*s) := by field_simp; ring
  rw [hc s hs y,hc a ha0 x,he,hq] at hj
  apply (mul_le_mul_iff_left₀ hs).mp
  linarith only [hj,mul_le_mul_of_nonneg_left has.le hp]

theorem sqrt_shift_space (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hc : TimeCorrection F D) (ht : 0 < T) (p x y : M) :
    |Real.sqrt (redLength F.S 0 p x T + (D+K^2+1)) -
     Real.sqrt (redLength F.S 0 p y T + (D+K^2+1))| ≤
      3 * (riemannianEDistOf (slice F 0 ht) x y).toReal := by
  have aux (z w : M) :
      Real.sqrt (redLength F.S 0 p w T + (D+K^2+1)) ≤
        Real.sqrt (redLength F.S 0 p z T + (D+K^2+1)) +
          3 * (riemannianEDistOf (slice F 0 ht) z w).toReal := by
    apply balance (by linarith only [terminal_nonneg h ht p z,hc.1,sq_nonneg K])
      ENNReal.toReal_nonneg
    intro δ hd hd'
    have hs := Real.sqrt_pos.mpr ht
    obtain ⟨ha,has⟩ := split_end hs hd hd'
    have he : Real.sqrt T - (Real.sqrt T - δ*Real.sqrt T) = δ*Real.sqrt T :=
      sub_sub_cancel _ _
    have h1 := length_earlier h hc hs ha has.le he p z
    have h2 := length_join h k hs ha has he p z w
    rw [Real.sq_sqrt ht.le] at h1 h2
    rw [slice_radius]
    linarith only [h1,h2,hd,mul_nonneg (sq_nonneg K) hd.le]
  have hy := aux y x
  rw [riemannianEDistOf_comm] at hy
  exact abs_le.mpr ⟨by linarith only [aux x y], by linarith only [hy]⟩

end AncientKRF.Reduced
end
