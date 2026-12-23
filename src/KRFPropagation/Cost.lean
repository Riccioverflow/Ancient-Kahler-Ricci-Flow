import KRFPropagation.Action
/-! # The reduced length at a fixed base time -/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.Reduced
set_option maxHeartbeats 900000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ b K a d T : ℝ} {γ : ℝ → M}


theorem prefix_radius (h : F.KappaSolution J κ) (hb : b ≤ 0)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I 1 γ) (ha : 0 ≤ a) (had : a ≤ d) :
    (Harnack.Height.radius F.S (γ 0) b (γ a))^2 ≤
      a*(2*lRegularizedAction F.S b γ 0 d) := by
  let g := F.S.metric b
  have he := integrableOn_inner_mfderiv_self_of_contMDiffOn g
    (hγ.contMDiffOn : ContMDiffOn 𝓘(ℝ,ℝ) I 1 γ (Icc 0 a))
  have hc := edistOf_le_budget g ha hγ.contMDiffOn he (prefix_energy h hb hγ ha had)
  rw [sub_zero] at hc
  have hu := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hc).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  have hp := action_nonneg h hb γ (ha.trans had)
  have hl := pow_le_pow_left₀ ENNReal.toReal_nonneg hu 2
  rw [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt (by positivity)] at hl
  exact hl

/-- A stationary comparison curve gives a uniform reduced-length bound
at the original point, for every backward scale and every pole time b ≤ 0. -/
theorem pole_upper (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (ht : 0 < T) (p : M) :
    redLength F.S b p p T ≤ K^2 := by
  have hpos : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ F.S.scalar (b-s) z :=
    fun _ hs z => (h.curvature ((sub_le_self _ hs.1).trans hb) z).1
  have hc : lCost F.S b p p T ≤ lRegularizedAction F.S b (fun _ => p) 0 (Real.sqrt T) :=
    lCost_le_lRegularizedAction_of_scalar_nonneg F.S ht.le hpos (fun _ => p) contMDiff_const
  have hu (s : ℝ) (_ : s ∈ Icc 0 (Real.sqrt T)) :
      2*s^2 * F.S.scalar (b-s^2) p ≤ 2*K^2 := by
    have hn := (sub_le_self b (sq_nonneg s)).trans hb
    have hx := (h.curvature hn p).1
    have hk := k _ hn p
    rw [Propagation.clock_sq hn] at hk
    have he := (le_div_iff₀ (show (0:ℝ) < 1-(b-s^2) by linarith)).mp hk
    linarith only [he,mul_nonneg (by linarith : (0:ℝ) ≤ 1-b) hx]
  have hcont : ContinuousOn (fun s : ℝ => 2*s^2 * F.S.scalar (b-s^2) p) (uIcc 0 (Real.sqrt T)) := by
    have e : Continuous (fun s : ℝ => (b-s^2,p)) := by fun_prop
    have hmaps : MapsTo (fun s : ℝ => (b-s^2,p)) (uIcc 0 (Real.sqrt T)) (Iic 0 ×ˢ univ) :=
      fun s _ => ⟨(sub_le_self b (sq_nonneg s)).trans hb,mem_univ _⟩
    have hs := F.onPast.scalarCont.comp e.continuousOn hmaps
    exact (show Continuous (fun s : ℝ => 2*s^2) by fun_prop).continuousOn.mul hs
  have hbound := intervalIntegral.integral_mono_on (μ := volume) (Real.sqrt_nonneg T) hcont.intervalIntegrable
    (intervalIntegrable_const (c := 2*K^2)) hu
  rw [intervalIntegral.integral_const,smul_eq_mul] at hbound
  rw [lRegularizedAction_const] at hc
  rw [redLength,div_le_iff₀ (by positivity)]
  linarith only [hc,hbound]

variable [ConnectedSpace M]

/-- The distance here is measured in the single metric at the pole time. -/
theorem distance_lower (h : F.KappaSolution J κ) (hb : b ≤ 0) (ht : 0 < T) (p y : M) :
    (Harnack.Height.radius F.S p b y)^2 / (4*T) ≤ redLength F.S b p y T := by
  have hs := Real.sqrt_pos.mpr ht
  rw [redLength,le_div_iff₀ (by positivity)]
  by_contra! hcost
  obtain ⟨α,hα,hp,hy,hb'⟩ :=
    exists_lRegularizedAction_lt_of_lCost_lt_of_preconnected F.S b p y T ht _ hcost
  have hx := prefix_radius h hb hα hs.le le_rfl
  rw [hp,hy] at hx
  have hq := mul_lt_mul_of_pos_left hb' (show 0 < 2*Real.sqrt T by positivity)
  have eq : (2*Real.sqrt T)*((Harnack.Height.radius F.S p b y)^2/(4*T)*(2*Real.sqrt T)) =
      (Harnack.Height.radius F.S p b y)^2 := by
    calc
      _ = (Harnack.Height.radius F.S p b y)^2 * (Real.sqrt T)^2 / T := by ring
      _ = _ := by rw [Real.sq_sqrt ht.le,mul_div_cancel_right₀ _ ht.ne']
  rw [eq] at hq
  linarith only [hq,hx]

end AncientKRF.Reduced
