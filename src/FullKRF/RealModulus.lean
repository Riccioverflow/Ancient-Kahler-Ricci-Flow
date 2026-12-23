import FullKRF.RealVolume

/-! # Spatial continuity of reduced length on rescaled balls
Adapted from H03 KRFPropagation.{Tail,Join,Move,Modulus}.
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {κ b K a d T : ℝ} {γ : ℝ → M}

open Harnack.Height
variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] {s δ : ℝ}


omit [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] in
theorem tail_energy (h : RealControl F) (hb : b ≤ 0)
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
    have hn := mul_nonneg (sq_nonneg r) (h.scalar (h1.trans h0) (γ r))
    change (F.S.metric (b-a^2)).inner (γ r) v v ≤ 2*((1/2:ℝ)*
      (F.S.metric (b-r^2)).inner (γ r) v v + 2*r^2*F.S.scalar (b-r^2) (γ r))
    linarith only [hv,hn]
  have hv := intervalIntegral.integral_mono_on has hi ((integrable F hb hγ a s).const_mul 2) hpoint
  rw [intervalIntegral.integral_const_mul] at hv
  exact hv

omit [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] in
theorem tail_distance (h : RealControl F) (hb : b ≤ 0)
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

omit [NeZero (Module.finrank ℝ E)] in
/-- A short interval ending at the remote slice has small multiplicative
distortion. The constant depends only on the scalar decay cap. -/
theorem short_distortion (h : RealControl F) (k : Propagation.Cap F K)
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
      by rw [← metricRicciAt_apply_eq_ricciTensor]; exact h.nonneg t ht0 z v
    rw [abs_of_nonneg hn]
    have hd := (h.nonneg t ht0 z).diag v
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {κ b K a d T : ℝ} {γ : ℝ → M}

open Harnack.Height
variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] {s δ : ℝ}


omit [BoundarylessManifold I M] in
/-- Dynamic programming for the original flow. All comparison curves
are smooth, so no assertion about differentiability of a cut point is used. -/
theorem join_tail (h : RealControl F) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (hs : 0 < s) (ha : s/2 ≤ a) (has : a < s) (p z y : M) :
    lCost F.S b p y (s^2) ≤ lCost F.S b p z (a^2) +
      ((radius F.S z (b-s^2) y)^2/(2*(s-a)) + 8*K^2*(s-a)) := by
  have ha' := (half_pos hs).trans_le ha
  let g := F.S.metric (b-s^2)
  let R := (riemannianEDistOf g z y).toReal+1
  have hR : riemannianEDistOf g z y < ENNReal.ofReal R :=
    (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr
      (lt_add_one _)
  have htop := (sub_le_self b (sq_nonneg s)).trans hb
  have hmc (r : ℝ) (hr : r ∈ Ioo a s) (x : M) (_ : x ∈ riemannianClosedBallOf g z R)
      (v : TangentSpace I x) :
      (F.S.metric (b-r^2)).inner x v v ≤ 1 * g.inner x v v := by
    rw [one_mul]
    have hu := sub_le_sub_left (pow_le_pow_left₀ (ha'.trans hr.1).le hr.2.le 2) b
    exact inner_mono h x v htop ((sub_le_self b (sq_nonneg r)).trans hb) hu
  obtain ⟨α,hα,hz,hy,_,hu⟩ := exists_lRegularizedAction_le_of_compact_ball F.S F.onPast b
    g z y has hR ((F.complete _ htop).closedEBall_isCompact _ _)
    (fun r _ => (sub_le_self b (sq_nonneg r)).trans hb) hmc
    (fun r hr x _ => slab_scalar k hb hs ha
      (sub_le_sub_left (pow_le_pow_left₀ ha'.le hr.1.le 2) b) x)
  obtain ⟨L,_,hc⟩ := curvature_sq h.bounded
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  have hj := lCost_le_add_lRegularizedAction_of_curvature_bound_on_carrier
    F.S F.onPast (L^2) b ha' has (fun _ ht => ht.2.trans hb)
    (fun t ht => hc t (ht.2.trans hb)) p α (hα.of_le (by simp))
  rw [hz,hy] at hj
  rw [one_mul] at hu
  refine hj.trans (add_le_add le_rfl (hu.trans (add_le_add le_rfl ?_)))
  have hcub : s^3-a^3 ≤ 3*s^2*(s-a) := by
    have hn := mul_nonneg (sq_nonneg (s-a)) (show 0 ≤ 2*s+a by linarith)
    linarith only [hn]
  calc
    _ ≤ (2*(4*K^2/s^2)/3)*(3*s^2*(s-a)) :=
      mul_le_mul_of_nonneg_left hcub (by positivity)
    _ = _ := by field_simp; ring

/-- Control the cost of a replacement without choosing a minimizing path. -/
theorem replace_tail (h : RealControl F) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (hs : 0 < s) (ha : s/2 ≤ a) (has : a < s)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I 1 γ) (y : M) :
    lCost F.S b (γ 0) y (s^2) ≤ lRegularizedAction F.S b γ 0 a +
      ((radius F.S (γ a) (b-s^2) y)^2/(2*(s-a)) + 8*K^2*(s-a)) := by
  have hn : ∀ t ∈ Icc 0 (a^2), ∀ z, 0 ≤ F.S.scalar (b-t) z :=
    fun _ ht z => (h.scalar ((sub_le_self _ ht.1).trans hb) z)
  have hc := lCost_le_lRegularizedAction_of_scalar_nonneg F.S (sq_nonneg a) hn γ hγ
  rw [Real.sqrt_sq ((half_pos hs).le.trans ha)] at hc
  exact (join_tail h k hb hs ha has (γ 0) (γ a) y).trans (add_le_add hc le_rfl)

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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {κ b K a d T : ℝ} {γ : ℝ → M}

open Harnack.Height
variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] {s δ : ℝ}


/-- The old action pays for the kinetic energy of the replacement.
The error is proportional to the fraction of time being replaced. -/
theorem action_move (h : RealControl F) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (hs : 0 < s) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I 1 γ) (y : M)
    (hxy : radius F.S (γ s) (b-s^2) y ≤ δ^2*s) :
    lCost F.S b (γ 0) y (s^2) ≤
      factor K δ * lRegularizedAction F.S b γ 0 s + (1+8*K^2)*δ*s := by
  let a := s-δ*s
  have ha : s/2 ≤ a := (split_end hs hd hd').1
  have has : a < s := (split_end hs hd hd').2
  have ha0 : 0 ≤ a := (half_pos hs).le.trans ha
  have he : s-a = δ*s := sub_sub_cancel _ _
  have htri : radius F.S (γ a) (b-s^2) y ≤
      Real.exp (8*K^2*δ)*radius F.S (γ a) (b-a^2) (γ s) +
        radius F.S (γ s) (b-s^2) y := by
    refine le_trans ?_ (add_le_add (short_distortion h k hb hs ha has.le he (γ a) (γ s)) le_rfl)
    exact riemannianEDistOf_toReal_triangle (F.S.metric (b-s^2)) (γ a) (γ s) y
      (riemannianEDistOf_ne_top _ _ _) (riemannianEDistOf_ne_top _ _ _)
  have hmove := move_energy hs has hd (by linarith only [hd']) he
    (tail_distance h hb hγ ha0 has.le) hxy ENNReal.toReal_nonneg htri ENNReal.toReal_nonneg
  have hadd := lRegularizedAction_add F.S b γ 0 a s (integrable F hb hγ 0 a)
    (integrable F hb hγ a s)
  have hcomp := replace_tail h k hb hs ha has hγ y
  have hprefix := le_mul_of_one_le_left (action_nonneg h hb γ ha0)
    (factor_ge (K := K) hd.le)
  rw [← hadd]
  change lCost F.S b (γ 0) y (s^2) ≤ lRegularizedAction F.S b γ 0 a +
    ((radius F.S (γ a) (b-s^2) y)^2/(2*(s-a)) + 8*K^2*(s-a)) at hcomp
  have herr : 8*K^2*(s-a) = 8*K^2*(δ*s) := by rw [he]
  linarith only [hmove,hcomp,hprefix,herr]

theorem cost_move (h : RealControl F) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (hs : 0 < s) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (p x y : M) (hxy : radius F.S x (b-s^2) y ≤ δ^2*s) :
    lCost F.S b p y (s^2) ≤ factor K δ*lCost F.S b p x (s^2) + (1+8*K^2)*δ*s := by
  have hp : 0 < factor K δ := zero_lt_one.trans_le (factor_ge hd.le)
  by_contra! hbad
  have hcut : lCost F.S b p x (s^2) <
      (lCost F.S b p y (s^2)-(1+8*K^2)*δ*s)/factor K δ :=
    (lt_div_iff₀' hp).mpr (by linarith only [hbad])
  obtain ⟨γ,hγ,h0,hx,hlt⟩ :=
    exists_lRegularizedAction_lt_of_lCost_lt_of_preconnected F.S b p x _ (sq_pos_of_pos hs) _ hcut
  rw [Real.sqrt_sq hs.le] at hx hlt
  have hq := action_move h k hb hs hd hd' hγ y (by rwa [hx])
  rw [h0] at hq
  linarith only [hq,(lt_div_iff₀' hp).mp hlt]

/-- Only the normalized distance between the endpoints enters the
hypothesis. The estimate is global and the pole may be terminal. -/
theorem length_move (h : RealControl F) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (ht : 0 < T) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (p x y : M) (hxy : (riemannianEDistOf (slice F b ht) x y).toReal ≤ δ^2) :
    redLength F.S b p y T ≤ factor K δ*redLength F.S b p x T + (1+8*K^2)*δ/2 := by
  have hs := Real.sqrt_pos.mpr ht
  rw [slice_radius,div_le_iff₀ hs] at hxy
  have hc := cost_move h k hb hs hd hd' p x y (by rwa [Real.sq_sqrt ht.le])
  rw [Real.sq_sqrt ht.le] at hc
  rw [redLength,redLength,div_le_iff₀ (by positivity),add_mul,mul_assoc (factor K δ),
      div_mul_cancel₀ _ (by positivity)]
  linarith only [hc]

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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {κ b K a d T : ℝ} {γ : ℝ → M}

open Harnack.Height
variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] {s δ : ℝ}


theorem modulus (h : RealControl F) (k : Propagation.Cap F K) (B : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ b ≤ (0:ℝ), ∀ (T : ℝ) (ht : 0 < T) (p x y : M),
      redLength F.S b p x T ≤ B → redLength F.S b p y T ≤ B →
      (riemannianEDistOf (slice F b ht) x y).toReal ≤ η →
        dist (redLength F.S b p x T) (redLength F.S b p y T) < ε := by
  obtain ⟨δ,hd,hle,hs⟩ := small_factor K B hε
  refine ⟨δ^2,by positivity,?_⟩
  intro b hb T ht p x y hx hy hxy
  have hab (u v : M) (hu : redLength F.S b p u T ≤ B)
      (h1 : (riemannianEDistOf (slice F b ht) u v).toReal ≤ δ^2) :
      redLength F.S b p v T - redLength F.S b p u T < ε := by
    have hm := length_move h k hb ht hd hle p u v h1
    have hpos := sub_nonneg.mpr (factor_ge (K := K) hd.le)
    linarith only [hm,mul_le_mul_of_nonneg_left hu hpos,hs]
  have hyx := hab x y hx hxy
  rw [riemannianEDistOf_comm] at hxy
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hyx],hab y x hy hxy⟩

end AncientKRF.RealReduced
end
