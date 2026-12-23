import KRFPropagation.Tight
import DifferentialGeometry.Geometry.Metric.Family.Comparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Estimates.Connector
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.DynamicProgramming

/-! # Comparing two terminal pieces of a regularized path -/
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ b K a d T : ℝ} {γ : ℝ → M}

open Harnack.Height
variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] {s δ : ℝ}


omit [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] in
theorem tail_energy (h : F.KappaSolution J κ) (hb : b ≤ 0)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I 1 γ) (ha : 0 ≤ a) (has : a ≤ s) :
    curveEnergy (F.S.metric (b-a^2)) γ a s ≤ 2*lRegularizedAction F.S b γ a s := by
  let g := F.S.metric (b-a^2)
  let e := fun r : ℝ => g.inner (γ r)
    (mfderiv 𝓘(ℝ,ℝ) I γ r (1:ℝ)) (mfderiv 𝓘(ℝ,ℝ) I γ r (1:ℝ))
  have hi : IntervalIntegrable e volume a s := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le has]
    exact integrableOn_inner_mfderiv_self_of_contMDiffOn g hγ.contMDiffOn
  have hpoint (r : ℝ) (hr : r ∈ Icc a s) :
      e r ≤ 2*lRegularizedLagrangian F.S b γ r := by
    let v := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) γ r
    have h0 := (sub_le_self b (sq_nonneg a)).trans hb
    have h1 : b-r^2 ≤ b-a^2 := sub_le_sub_left (pow_le_pow_left₀ ha hr.1 2) _
    have hv := inner_mono h (γ r) v (h1.trans h0) h0 h1
    change (F.S.metric (b-a^2)).inner (γ r) v v ≤ (F.S.metric (b-r^2)).inner (γ r) v v at hv
    have hn := mul_nonneg (sq_nonneg r) (h.curvature (h1.trans h0) (γ r)).1
    change (F.S.metric (b-a^2)).inner (γ r) v v ≤ 2*((1/2:ℝ)*
      (F.S.metric (b-r^2)).inner (γ r) v v + 2*r^2*F.S.scalar (b-r^2) (γ r))
    linarith only [hv,hn]
  have hv := intervalIntegral.integral_mono_on has hi ((integrable F hb hγ a s).const_mul 2) hpoint
  rw [intervalIntegral.integral_const_mul] at hv
  exact hv

omit [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] in
theorem tail_distance (h : F.KappaSolution J κ) (hb : b ≤ 0)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I 1 γ) (ha : 0 ≤ a) (has : a ≤ s) :
    (radius F.S (γ a) (b-a^2) (γ s))^2 ≤
      (s-a)*(2*lRegularizedAction F.S b γ a s) := by
  have he := integrableOn_inner_mfderiv_self_of_contMDiffOn (F.S.metric (b-a^2))
    (hγ.contMDiffOn : ContMDiffOn 𝓘(ℝ,ℝ) I 1 γ (Icc a s))
  have hc := edistOf_le_budget _ has hγ.contMDiffOn he (tail_energy h hb hγ ha has)
  have hu := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hc).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  have hh := pow_le_pow_left₀ ENNReal.toReal_nonneg hu 2
  rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr has),
      Real.sq_sqrt (mul_nonneg (by norm_num) (action_nonneg h hb γ has))] at hh
  exact hh

omit [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem slab_scalar (h : Propagation.Cap F K) (hb : b ≤ 0) (hs : 0 < s) (hs' : s/2 ≤ a)
    {t : ℝ} (ht : t ≤ b-a^2) (z : M) : F.S.scalar t z ≤ 4*K^2/s^2 := by
  have ht' := (ht.trans (sub_le_self _ (sq_nonneg a))).trans hb
  have hc := h t ht' z
  rw [Propagation.clock_sq ht'] at hc
  have hlow : (s/2)^2 ≤ 1-t := by
    have hq := pow_le_pow_left₀ (half_pos hs).le hs' 2
    linarith only [hq,ht,hb]
  refine hc.trans ?_
  rw [div_le_div_iff₀ (by linarith : 0 < 1-t) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hlow (sq_nonneg K)]

omit [NeZero (Module.finrank ℝ E)] in
/-- A short interval ending at the remote slice has small multiplicative
distortion. The constant depends only on the scalar decay cap. -/
theorem short_distortion (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (hs : 0 < s) (ha : s/2 ≤ a) (has : a ≤ s)
    (he : s-a = δ*s) (p y : M) :
    radius F.S p (b-s^2) y ≤ Real.exp (8*K^2*δ) * radius F.S p (b-a^2) y := by
  have ha' := (half_pos hs).le.trans ha
  have hab : b-s^2 ≤ b-a^2 := sub_le_sub_left (pow_le_pow_left₀ ha' has 2) b
  have htop := (sub_le_self b (sq_nonneg a)).trans hb
  have hpde := metricPDE_Icc F.S F.onPast (a := b-s^2) (b := b-a^2)
    (fun _ h => h.2.trans htop) (fun _ h => h.2.trans_le htop)
  have hRic (t : ℝ) (ht : t ∈ Icc (b-s^2) (b-a^2)) (z : M) (v : TangentSpace I z) :
      |ricciTensor (F.S.metric t) z v v| ≤ 4*K^2/s^2 * (F.S.metric t).inner z v v := by
    have ht0 := ht.2.trans htop
    have hn : 0 ≤ ricciTensor (F.S.metric t) z v v :=
      by rw [← metricRicciAt_apply_eq_ricciTensor]; exact ricci_nonneg (h.kahler t ht0) z (h.bk t ht0 z) v
    rw [abs_of_nonneg hn]
    have hd := Radial.ricci_diag (h.kahler t ht0) z (h.bk t ht0 z) v
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (slab_scalar k hb hs ha ht.2 z) (metric_inner_self_nonneg (F.S.metric t) z v))
    exact hd
  have hu := (riemannianEDistOf_exp_bounds_of_abs_ricciTensor_le F.S.metric
    (fun r hr x v => hpde r hr x v v) hRic
    (s := b-s^2) (t := b-a^2) ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ p y).2
  have hd := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (riemannianEDistOf_ne_top _ _ _)) hu
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hab)] at hd
  refine hd.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg)
  rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hs)]
  have hq : b-a^2-(b-s^2) ≤ 2*s*(δ*s) := by
    rw [← he]
    linarith only [sq_nonneg (s-a)]
  linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg K)]

end AncientKRF.Reduced
