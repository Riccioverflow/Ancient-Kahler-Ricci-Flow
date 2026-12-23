import FullKRF.RealScalar
import KRFPropagation.Result

/-! # Real Type-I flows and two-sided estimates for reduced length
Adapted from H03 KRFPropagation.{Action,Cost,Upper}.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
namespace AncientKRF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M}

/-- The two geometric estimates needed for the reduced-length arguments. -/
structure RealControl (F : AncientFlow I M) : Prop where
  nonneg : RealPropagation.Nonneg F
  bounded : F.UniformCurvature

omit [I.Boundaryless] in
theorem RealControl.scalar (h : RealControl F) {s : ℝ} (hs : s ≤ 0) (z : M) :
    0 ≤ F.S.scalar s z := (h.nonneg s hs z).scalar

end AncientKRF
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {κ b K a d T : ℝ} {γ : ℝ → M}


omit [BoundarylessManifold I M] in
theorem coefficient (h : RealControl F) (hb : b ≤ 0)
    (r : ℝ) (y : M) (v : TangentSpace I y) :
    (F.S.metric b).inner y v v ≤ (F.S.metric (b-r^2)).inner y v v := by
  have hs := sub_le_self b (sq_nonneg r)
  have ha : ∀ t ∈ Ioo (b-r^2) b, ∀ z : M, ∀ w : TangentSpace I z,
      0 ≤ F.S.ricciAt t z (vec2 w w) := by
    intro t ht z w
    have ht' := ht.2.le.trans hb
    exact h.nonneg t ht' z w
  exact Estimates.metric_inner_antitoneOn_of_ricci_nonnegative_interior
    F.S F.onPast (fun _ ht => ht.2.trans hb)
    (fun _ ht => ht.2.trans_le hb) ha y v ⟨le_rfl,hs⟩ ⟨hs,le_rfl⟩ hs

omit [I.Boundaryless] in
theorem lagrangian_nonneg (h : RealControl F) (hb : b ≤ 0)
    (γ : ℝ → M) (r : ℝ) : 0 ≤ lRegularizedLagrangian F.S b γ r := by
  have hn := (h.scalar ((sub_le_self b (sq_nonneg r)).trans hb) (γ r))
  exact (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg r)) hn).trans
    (potential_le (F := F) b γ r)

omit [I.Boundaryless] in
theorem action_nonneg (h : RealControl F) (hb : b ≤ 0) (γ : ℝ → M)
    (had : a ≤ d) : 0 ≤ lRegularizedAction F.S b γ a d :=
  intervalIntegral.integral_nonneg had fun r _ => lagrangian_nonneg h hb γ r

/-- The metric at the pole time controls every prefix of the curve.
No curvature operator or differential Harnack assumption is used. -/
theorem prefix_energy (h : RealControl F) (hb : b ≤ 0)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I 1 γ) (ha : 0 ≤ a) (had : a ≤ d) :
    curveEnergy (F.S.metric b) γ 0 a ≤ 2*lRegularizedAction F.S b γ 0 d := by
  let g := F.S.metric b
  let e := fun r : ℝ => g.inner (γ r)
    (mfderiv 𝓘(ℝ,ℝ) I γ r (1:ℝ)) (mfderiv 𝓘(ℝ,ℝ) I γ r (1:ℝ))
  have hi : IntervalIntegrable e volume 0 a := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le ha]
    exact integrableOn_inner_mfderiv_self_of_contMDiffOn g hγ.contMDiffOn
  have j := integrable F hb hγ 0 a
  have hj (r : ℝ) (_ : r ∈ Icc 0 a) : e r ≤ 2*lRegularizedLagrangian F.S b γ r := by
    let v := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) γ r
    have h1 := coefficient h hb r (γ r) v
    have h2 := (h.scalar ((sub_le_self b (sq_nonneg r)).trans hb) (γ r))
    have h3 := mul_nonneg (sq_nonneg r) h2
    change (F.S.metric b).inner (γ r) v v ≤ 2*((1/2:ℝ)*
      (F.S.metric (b-r^2)).inner (γ r) v v + 2*r^2 * F.S.scalar (b-r^2) (γ r))
    linarith only [h1,h3]
  have hq := intervalIntegral.integral_mono_on ha hi (j.const_mul 2) hj
  rw [intervalIntegral.integral_const_mul] at hq
  have hsum := lRegularizedAction_add F.S b γ 0 a d j (integrable F hb hγ a d)
  have hpos := action_nonneg h hb γ had
  change curveEnergy (F.S.metric b) γ 0 a ≤ 2*lRegularizedAction F.S b γ 0 a at hq
  linarith only [hsum,hpos,hq]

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {κ b K a d T : ℝ} {γ : ℝ → M}


theorem prefix_radius (h : RealControl F) (hb : b ≤ 0)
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
theorem pole_upper (h : RealControl F) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (ht : 0 < T) (p : M) :
    redLength F.S b p p T ≤ K^2 := by
  have hpos : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ F.S.scalar (b-s) z :=
    fun _ hs z => (h.scalar ((sub_le_self _ hs.1).trans hb) z)
  have hc : lCost F.S b p p T ≤ lRegularizedAction F.S b (fun _ => p) 0 (Real.sqrt T) :=
    lCost_le_lRegularizedAction_of_scalar_nonneg F.S ht.le hpos (fun _ => p) contMDiff_const
  have hu (s : ℝ) (_ : s ∈ Icc 0 (Real.sqrt T)) :
      2*s^2 * F.S.scalar (b-s^2) p ≤ 2*K^2 := by
    have hn := (sub_le_self b (sq_nonneg s)).trans hb
    have hx := (h.scalar hn p)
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
theorem distance_lower (h : RealControl F) (hb : b ≤ 0) (ht : 0 < T) (p y : M) :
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {κ b K a d T : ℝ} {γ : ℝ → M}


/-- On a regularized comparison curve the kinetic energy is largest
when the velocity is measured with the earliest metric. -/
theorem lagrangian_upper (h : RealControl F) (k : Propagation.Cap F K)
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
    have hy := mul_nonneg (show (0:ℝ) ≤ 1-b by linarith) (h.scalar hn (γ s))
    linarith only [hx,hy]
  exact add_le_add (mul_le_mul_of_nonneg_left hkin (by norm_num : (0:ℝ) ≤ 1/2)) hu

theorem comparison_action_upper (h : RealControl F) (k : Propagation.Cap F K)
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
theorem endpoint_upper (h : RealControl F) (k : Propagation.Cap F K)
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
    fun _ hv z => (h.scalar ((sub_le_self _ hv.1).trans hb) z)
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

end AncientKRF.RealReduced
end
