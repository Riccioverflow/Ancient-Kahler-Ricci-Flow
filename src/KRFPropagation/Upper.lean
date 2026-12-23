import KRFPropagation.Terminal
import DifferentialGeometry.Geometry.Metric.CurveEnergy.Minimizing

/-! # An upper bound with the distance at the remote endpoint -/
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


/-- On a regularized comparison curve the kinetic energy is largest
when the velocity is measured with the earliest metric. -/
theorem lagrangian_upper (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (ht : 0 < T) (γ : ℝ → M) {s : ℝ} (hs : s ∈ Icc 0 (Real.sqrt T)) :
    lRegularizedLagrangian F.S b γ s ≤
      (1/2:ℝ) * (F.S.metric (b-T)).inner (γ s)
        (mfderiv 𝓘(ℝ,ℝ) I γ s (1:ℝ)) (mfderiv 𝓘(ℝ,ℝ) I γ s (1:ℝ)) + 2*K^2 := by
  have ht' := pow_le_pow_left₀ hs.1 hs.2 2
  rw [Real.sq_sqrt ht.le] at ht'
  have hn := (sub_le_self b (sq_nonneg s)).trans hb
  let v := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) γ s
  have hkin := coefficient h hn (Real.sqrt (T-s^2)) (γ s) v
  rw [Real.sq_sqrt (sub_nonneg.mpr ht'),show b-s^2-(T-s^2) = b-T by ring] at hkin
  have hu : 2*s^2*F.S.scalar (b-s^2) (γ s) ≤ 2*K^2 := by
    have hd := k _ hn (γ s)
    rw [Propagation.clock_sq hn] at hd
    have hx := (le_div_iff₀ (show 0 < 1-(b-s^2) by linarith)).mp hd
    have hy := mul_nonneg (show (0:ℝ) ≤ 1-b by linarith) (h.curvature hn (γ s)).1
    linarith only [hx,hy]
  exact add_le_add (mul_le_mul_of_nonneg_left hkin (by norm_num : (0:ℝ) ≤ 1/2)) hu

theorem comparison_action_upper (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (ht : 0 < T) (hγ : ContMDiff 𝓘(ℝ,ℝ) I 1 γ) :
    lRegularizedAction F.S b γ 0 (Real.sqrt T) ≤
      (1/2:ℝ)*curveEnergy (F.S.metric (b-T)) γ 0 (Real.sqrt T) + Real.sqrt T*(2*K^2) := by
  let g := F.S.metric (b-T)
  let e := fun s : ℝ => g.inner (γ s)
    (mfderiv 𝓘(ℝ,ℝ) I γ s (1:ℝ)) (mfderiv 𝓘(ℝ,ℝ) I γ s (1:ℝ))
  have hE : IntervalIntegrable e volume 0 (Real.sqrt T) := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le (Real.sqrt_nonneg T)]
    exact integrableOn_inner_mfderiv_self_of_contMDiffOn g hγ.contMDiffOn
  have he := hE.const_mul (1/2:ℝ)
  have hc : IntervalIntegrable (fun _ : ℝ => 2*K^2) volume 0 (Real.sqrt T) :=
    intervalIntegrable_const
  have hbound := intervalIntegral.integral_mono_on (Real.sqrt_nonneg T)
    (integrable F hb hγ 0 (Real.sqrt T)) (he.add hc)
    (fun _ hs => lagrangian_upper h k hb ht γ hs)
  rw [intervalIntegral.integral_add he hc,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hbound
  exact hbound

variable [ConnectedSpace M]

/-- Both the coefficient 1/4 and the normalization by T agree with the
Euclidean action. The additive constant accounts for the scalar term. -/
theorem endpoint_upper (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (ht : 0 < T) (p y : M) :
    redLength F.S b p y T ≤ K^2 + (Harnack.Height.radius F.S p (b-T) y)^2/(4*T) := by
  have hs := Real.sqrt_pos.mpr ht
  have hc := F.complete (b-T) ((sub_le_self b ht.le).trans hb)
  obtain ⟨α,hα,hp,hy,he⟩ :=
    DifferentialGeometry.Geometry.Metric.CurveEnergy.exists_contMDiff_curve_energy_eq_riemannianEDistOf_sq_div
      (F.S.metric (b-T)) hc p y (riemannianEDistOf_ne_top _ _ _) (Real.sqrt T) hs
  have hγ : ContMDiff 𝓘(ℝ,ℝ) I 1 α := hα.of_le (by simp)
  have ha := comparison_action_upper h k hb ht hγ
  rw [he] at ha
  have hpos : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ F.S.scalar (b-s) z :=
    fun _ hv z => (h.curvature ((sub_le_self _ hv.1).trans hb) z).1
  have hu := lCost_le_lRegularizedAction_of_scalar_nonneg F.S ht.le hpos α hγ
  rw [hp,hy] at hu
  rw [redLength,div_le_iff₀ (by positivity)]
  refine (hu.trans ha).trans_eq ?_
  unfold Harnack.Height.radius
  generalize (riemannianEDistOf (F.S.metric (b-T)) p y).toReal = d
  have hr : (Real.sqrt T)^2 = T := Real.sq_sqrt ht.le
  have hdiv : d^2 / Real.sqrt T = d^2 * Real.sqrt T / T := by
    rw [div_eq_div_iff hs.ne' ht.ne']
    rw [mul_assoc,← sq,hr]
  rw [hdiv]
  ring

end AncientKRF.Reduced
