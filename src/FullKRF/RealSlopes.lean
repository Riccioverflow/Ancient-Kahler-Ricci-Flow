import FullKRF.RealMinimizer
import FullKRF.RealWindow
import KRFShrinker.ScalarScale

/-! # Space and time estimates for terminal reduced lengths
Adapted from H03-continue KRFShrinker.{Retiming,SpaceSlope,TimeSlope}.
-/

/-
Adapted from DifferentialGeometry, LGeometry/Action/Regularized/Retiming.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for H03: keep an additive, time-weighted scalar error in the
pointwise comparison and integrate it along the retimed curve.
-/

/-! # Retiming a terminal minimizer at a shorter backward time -/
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
set_option maxHeartbeats 3200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {κ b T : ℝ}
  [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]

open Harnack.Height
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

omit [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem action_mul_error
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b c a R : ℝ} (ha : 0 ≤ a) (hc : 1 ≤ c)
    (hsource : ∀ s ∈ Icc 0 a, b - s ^ 2 ∈ D.carrier)
    (htarget : ∀ s ∈ Icc 0 (c * a), -(s ^ 2) ∈ D.carrier)
    (hmetric : ∀ s ∈ Icc 0 a, ∀ x : M, ∀ v : TangentSpace I x,
      (S.metric (b - s ^ 2)).inner x v v ≤
        (S.metric (-((c * s) ^ 2))).inner x v v)
    (hscalar : ∀ s ∈ Icc 0 a, ∀ x : M,
      s^2 * S.scalar (b - s ^ 2) x ≤ s^2 * S.scalar (-((c * s) ^ 2)) x + R)
    (hnonneg : ∀ s ∈ Icc 0 a, ∀ x : M,
      0 ≤ S.scalar (-((c * s) ^ 2)) x)
    (alpha : ℝ → M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha) :
    lRegularizedAction S b (fun s => alpha (c * s)) 0 a ≤
      c * lRegularizedAction S 0 alpha 0 (c * a) + 2 * R * a := by
  have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hc2 : 1 ≤ c ^ 2 := by nlinarith
  have hbeta : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun s => alpha (c * s)) :=
    halpha.comp (contDiff_const.mul contDiff_id).contMDiff
  have hsourceCont :
      ContinuousOn (lRegularizedLagrangian S b (fun s => alpha (c * s))) (Icc 0 a) := by
    have h := lRegularizedLagrangian_continuousOn_carrier S hS
      (fun s => alpha (c * s)) hbeta
    simpa only [Function.comp_def, id_eq] using
      h.comp (continuous_const.prodMk continuous_id).continuousOn hsource
  have htargetCont : ContinuousOn (lRegularizedLagrangian S 0 alpha) (Icc 0 (c * a)) := by
    have h := lRegularizedLagrangian_continuousOn_carrier S hS alpha halpha
    apply h.comp (continuous_const.prodMk continuous_id).continuousOn
    intro s hs
    change 0 - s ^ 2 ∈ D.carrier
    simpa only [zero_sub] using htarget s hs
  have hscaledCont :
      ContinuousOn (fun s => lRegularizedLagrangian S 0 alpha (c * s)) (Icc 0 a) :=
    htargetCont.comp (continuous_const.mul continuous_id).continuousOn
      (fun s hs => ⟨mul_nonneg hcpos.le hs.1,
        mul_le_mul_of_nonneg_left hs.2 hcpos.le⟩)
  have hpoint (s : ℝ) (hs : s ∈ Icc 0 a) :
      lRegularizedLagrangian S b (fun r => alpha (c * r)) s ≤
        c ^ 2 * lRegularizedLagrangian S 0 alpha (c * s) + 2 * R := by
    have hv := DifferentialGeometry.Geometry.Metric.Defs.lVelocity_comp_mul_of_mdifferentiableAt alpha c s
      ((halpha.mdifferentiable (by simp)).mdifferentiableAt)
    have hquad :
        (S.metric (b - s ^ 2)).inner (alpha (c * s))
          (c • DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (c * s))
          (c • DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (c * s)) =
        c ^ 2 * (S.metric (b - s ^ 2)).inner (alpha (c * s))
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (c * s))
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (c * s)) := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    have hkin := mul_le_mul_of_nonneg_left
      (hmetric s hs (alpha (c * s)) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (c * s)))
      (sq_nonneg c)
    have hscal := hscalar s hs (alpha (c * s))
    have hfactor : 1 ≤ c ^ 2 * c ^ 2 :=
      one_le_mul_of_one_le_of_one_le hc2 hc2
    have hpot := mul_le_mul_of_nonneg_right hfactor
      (mul_nonneg (by positivity : 0 ≤ 2 * s ^ 2) (hnonneg s hs (alpha (c * s))))
    dsimp only [lRegularizedLagrangian]
    rw [hv, hquad]
    simp only [zero_sub] at *
    linarith only [hpot,hkin,hscal]
  have h₁ := (hscaledCont.intervalIntegrable_of_Icc (μ := volume) ha).const_mul (c ^ 2)
  have h₂ : IntervalIntegrable (fun _ : ℝ => 2 * R) volume 0 a := intervalIntegrable_const
  have hint := intervalIntegral.integral_mono_on (μ := volume) ha
    (hsourceCont.intervalIntegrable_of_Icc ha) (h₁.add h₂) hpoint
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left _ hcpos.ne', mul_zero, smul_eq_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  change lRegularizedAction S b (fun s => alpha (c * s)) 0 a ≤
    c ^ 2 * (c⁻¹ * lRegularizedAction S 0 alpha 0 (c * a)) + a * (2 * R) at hint
  exact hint.trans_eq (by rw [← mul_assoc, show c ^ 2 * c⁻¹ = c by field_simp, mul_comm a])

/-- A single additive correction makes the time-weighted reduced length monotone. -/
def TimeCorrection (F : AncientFlow I M) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ p y : M, ∀ a s : ℝ, 0 < a → a ≤ s →
    (redLength F.S 0 p y (a^2) + D) * a^2 ≤
      (redLength F.S 0 p y (s^2) + D) * s^2

theorem time_correction (h : RealControl F) (hi : F.IsTypeI) :
    ∃ D : ℝ, TimeCorrection F D := by
  obtain ⟨R,hR,hsc⟩ := scalar_retime hi
  refine ⟨R,hR,fun p y a s ha has => ?_⟩
  have hs := ha.trans_le has
  let c := s/a
  have hc : 1 ≤ c := (one_le_div ha).mpr has
  have he : c*a = s := div_mul_cancel₀ _ ha.ne'
  obtain ⟨α,hα,hp,hy,hact⟩ := terminal_minimizer F h p y (sq_pos_of_pos hs)
  rw [Real.sqrt_sq hs.le] at hy hact
  have hm (r : ℝ) (_ : r ∈ Icc 0 a) (x : M) (v : TangentSpace I x) :
      (F.S.metric (0-r^2)).inner x v v ≤
        (F.S.metric (-((c*r)^2))).inner x v v := by
    have hr : r^2 ≤ (c*r)^2 := by
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
    exact inner_mono h x v (show -((c*r)^2) ≤ 0 from neg_nonpos.mpr (sq_nonneg _))
      (show 0-r^2 ≤ 0 from sub_nonpos.mpr (sq_nonneg _)) (by linarith)
  have hr := action_mul_error F.S F.onPast (b := 0) (R := R*(c^2-1)) ha.le hc
    (fun r _ => show 0-r^2 ≤ 0 from sub_nonpos.mpr (sq_nonneg _))
    (fun r _ => show -(r^2) ≤ 0 from neg_nonpos.mpr (sq_nonneg _))
    hm (fun r _ x => by rw [zero_sub]; exact hsc c hc r x)
    (fun r _ x => (h.scalar (neg_nonpos.mpr (sq_nonneg _)) x)) α hα
  rw [he,hact] at hr
  have hb : ContMDiff 𝓘(ℝ,ℝ) I 1 (fun r => α (c*r)) :=
    hα.comp (contDiff_const.mul contDiff_id).contMDiff
  have ht := lCost_le_lRegularizedAction_of_scalar_nonneg F.S (T := 0) (sq_nonneg a)
    (fun _ hu x => (h.scalar (sub_nonpos.mpr hu.1) x)) _ hb
  simp only [Real.sqrt_sq ha.le,mul_zero,hp,he,hy] at ht
  have ht' := ht.trans hr
  rw [redLength,redLength,Real.sqrt_sq ha.le,Real.sqrt_sq hs.le]
  dsimp [c] at ht'
  field_simp at ht' ⊢
  linarith only [ht']

end AncientKRF.RealReduced
end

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
namespace AncientKRF.RealReduced
open AncientKRF.Reduced
set_option maxHeartbeats 3200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {κ b T : ℝ}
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
theorem terminal_nonneg (h : RealControl F) (ht : 0 < T) (p x : M) :
    0 ≤ redLength F.S 0 p x T :=
  (div_nonneg (sq_nonneg _) (by positivity)).trans (distance_lower h le_rfl ht p x)

omit [NeZero (Module.finrank ℝ E)] in
theorem length_earlier (h : RealControl F) (hc : TimeCorrection F D)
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

theorem length_join (h : RealControl F) (k : Propagation.Cap F K)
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

theorem sqrt_shift_space (h : RealControl F) (k : Propagation.Cap F K)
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

end AncientKRF.RealReduced
end

/-! # A scale-independent Lipschitz estimate in the backward time ratio -/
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
set_option maxHeartbeats 3200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {κ b T : ℝ}
  [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]

open Harnack.Height
variable {K D r u : ℝ}

private theorem length_time_ordered (h : RealControl F) (k : Propagation.Cap F K)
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

theorem length_time_slope (h : RealControl F) (k : Propagation.Cap F K)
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

end AncientKRF.RealReduced
end
