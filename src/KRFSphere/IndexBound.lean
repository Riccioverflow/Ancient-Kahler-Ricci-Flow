import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Comparison.Variation.GeodesicEndpoints
import DifferentialGeometry.Geometry.Comparison.FarPoint
import DifferentialGeometry.Geometry.Comparison.Hessian.AlongGeodesic
import DifferentialGeometry.Geometry.Comparison.Busemann.Support.CoraySmoothSupport
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Velocity

/-! # Distance supports and the second variation of energy

We vary the initial endpoint along an arbitrary geodesic and fix the far
endpoint. The distance comparison follows from a minimum of the sum of the
lower support and half the variation energy.

The scalar energy estimates and the Hessian identity along a geodesic adapt
DifferentialGeometry.Geometry.Comparison.FarPoint (lines 271–330) and
DifferentialGeometry.Geometry.Comparison.Busemann.Support.LineDistanceSupport
(revision 260d78bde1734eea2c25ed8b015c254d680f481f).
Copyright 2026 The DifferentialGeometry contributors, Apache-2.0.
See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Topology Manifold ContDiff NNReal ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Exponential.Intrinsic
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Sphere.Ray
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false


section Energy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
def halfEnergy
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (L s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * curveEnergy (I := I) g (fun t : ℝ ↦ f s t) 0 L

lemma halfEnergy_differentiable
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (L : ℝ)
    (hf : Coordinates.IsSmoothVariation (I := I) f) :
    Differentiable ℝ (halfEnergy (I := I) g f L) := by
  intro s
  exact ((curveEnergy_hasDerivAt (I := I) (M := M) g f hf 0 L s).const_mul
    (1 / 2 : ℝ)).differentiableAt

lemma riemannianEDistOf_sq_le_variation_energy
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (L s : ℝ)
    (hf : Coordinates.IsSmoothVariation (I := I) f) (hL : 0 ≤ L) :
    (riemannianEDistOf (I := I) g (f s 0) (f s L)).toReal ^ 2 ≤
      L * curveEnergy (I := I) g (fun t : ℝ ↦ f s t) 0 L := by
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) (fun t : ℝ ↦ f s t) := by
      have hincl : ContMDiff 𝓘(ℝ, ℝ)
          (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ)
          (fun t : ℝ ↦ (s, t)) := contMDiff_const.prodMk contMDiff_id
      exact (hf : ContMDiff _ _ _ _).comp hincl
  have hcontinuous : Continuous (fun t : ℝ ↦ Curve.speedSq (I := I) g f s t) := by
      exact (Curve.speedSq_contDiff (I := I) (M := M) g f hf).continuous.comp
        (continuous_const.prodMk continuous_id)
  simpa only [sub_zero] using
    DifferentialGeometry.Geometry.Metric.riemannianEDistOf_toReal_sq_le_curveEnergy (I := I) g hL
      (hsmooth.of_le (by norm_num)).contMDiffOn
      hcontinuous.continuousOn.integrableOn_Icc

lemma halfEnergy_zero_eq
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (L : ℝ)
    (hL : 0 ≤ L)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (f 0 t)
        (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ f 0 u) t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ f 0 u) t (1 : ℝ)) = 1) :
    halfEnergy (I := I) g f L 0 = L / 2 := by
  have henergy : curveEnergy (I := I) g (fun t : ℝ ↦ f 0 t) 0 L = L := by
    change (∫ t in (0 : ℝ)..L,
      g.inner (f 0 t)
        (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ f 0 u) t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ f 0 u) t (1 : ℝ))) = L
    calc
      _ = ∫ _t in (0 : ℝ)..L, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact hunit t (by simpa only [Set.uIcc_of_le hL] using ht)
      _ = L := by simp
  rw [halfEnergy, henergy]
  ring

end Energy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {g : SmoothRiemannianMetric I M}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem dist_le (hn : IsMetricNorm (I := I) (M := M) g)
    {f : ℝ → ℝ → M} {L : ℝ} (hl : 0 < L)
    (hf : Coordinates.IsSmoothVariation (I := I) f) (s : ℝ) :
    dist (f s 0) (f s L) ≤ L / 2 + halfEnergy g f L s := by
  have h := riemannianEDistOf_sq_le_variation_energy g f L s hf hl.le
  rw [riemannianEDistOf_eq_riemannianEDist g hn,← IsRiemannianManifold.out,
    edist_dist,ENNReal.toReal_ofReal dist_nonneg] at h
  apply le_of_mul_le_mul_left _ hl
  unfold halfEnergy
  nlinarith only [h,sq_nonneg (L - dist (f s 0) (f s L))]


variable {c : ℝ → M} {L : ℝ}

/-- The longitudinal direction is allowed. Only the far endpoint is fixed. -/
theorem trial (hn : IsMetricNorm (I := I) (M := M) g)
    {W : ∀ t, TangentSpace I (c t)}
    (hs : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,W t⟩ : TangentBundle I M))) :
    ∃ f : ℝ → ℝ → M, Coordinates.IsSmoothVariation (I := I) f ∧
      f 0 = c ∧ (∀ L, W L = 0 → ∀ s, f s L = c L) ∧
      (∀ t, (fun s => f s t) = intrinsicGeodesic g hn (c t) (W t)) ∧
      @Eq (ℝ → E) (centralVariationField (I := I) f) W := by
  let f (s t : ℝ) := intrinsicGeodesic g hn (c t) (W t) s
  refine ⟨f,?_,funext fun t => intrinsicGeodesic_zero g hn _ _,?_,fun _ => rfl,?_⟩
  · have hv : ContMDiff ((Iᵣ).prod Iᵣ) I.tangent ∞ (fun q : ℝ × ℝ =>
        (⟨c q.2,q.1 • W q.2⟩ : TangentBundle I M)) :=
      contMDiff_fst.smul_bundle (hs.comp contMDiff_snd)
    have hx := (intrinsicExp_smooth g hn).comp hv
    have h : (fun q : ℝ × ℝ => f q.1 q.2) =
        (fun y : TangentBundle I M => expMapIntrinsic g hn y.proj y.snd) ∘
        (fun q : ℝ × ℝ => (⟨c q.2,q.1 • W q.2⟩ : TangentBundle I M)) := by
      funext q
      exact (intrinsicGeodesic_smul g hn (c q.2) (W q.2) q.1).symm
    unfold Coordinates.IsSmoothVariation
    rw [h]
    exact hx.of_le (by decide)
  · intro L he s
    unfold f
    rw [← intrinsicGeodesic_smul,he,smul_zero]
    have h := intrinsicGeodesic_smul g hn (c L) 0 0
    rwa [smul_zero,intrinsicGeodesic_zero] at h
  exact funext fun t => intrinsicGeodesic_mfderiv_zero g hn (c t) (W t)

theorem continuous_index (hn : IsMetricNorm (I := I) (M := M) g)
    {W : ∀ t, TangentSpace I (c t)}
    (hs : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,W t⟩ : TangentBundle I M)))
    (L : ℝ) : ContinuousOn (indexFormIntegrand (I := I) g c W W) (Icc 0 L) := by
  obtain ⟨f,hf,hc',_,_,hW⟩ := trial hn hs
  have h := centralVariation_indexFormIntegrand_continuousOn g f hf L
  change ContinuousOn (indexFormIntegrand (I := I) g (f 0)
    (centralVariationField (I := I) f : ℝ → E) (centralVariationField (I := I) f : ℝ → E)) (Icc 0 L) at h
  rw [hW,hc'] at h
  exact h

theorem trial_second (hn : IsMetricNorm (I := I) (M := M) g)
    (hc : IsGeodesic (I := I) g c) (hl : 0 < L)
    {W : ∀ t, TangentSpace I (c t)}
    (hs : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,W t⟩ : TangentBundle I M)))
    (he : W L = 0) :
    ∃ f : ℝ → ℝ → M, Coordinates.IsSmoothVariation (I := I) f ∧
      f 0 = c ∧ (∀ s, f s L = c L) ∧
      (fun s => f s 0) = intrinsicGeodesic g hn (c 0) (W 0) ∧
      HasDerivAt (deriv (fun s => curveEnergy (I := I) g (f s) 0 L))
        (2 * indexForm (I := I) g c 0 L W W) 0 := by
  obtain ⟨f,hf,hc',he',hgeo,hW⟩ := trial hn hs
  refine ⟨f,hf,hc',he' L he,hgeo 0,?_⟩
  have hb (t : ℝ) : HasGeodesicEquationAt (I := I) g (fun s => f s t) 0 := by
    rw [hgeo]
    exact intrinsicGeodesic_isGeodesic g hn _ _ _
  have h := secondVariation_curveEnergy_geodesicEndpoints g f L hf hl
    (hc' ▸ hc.isGeodesicOn _) (hb 0) (hb L)
  change HasDerivAt _ (2 * indexForm (I := I) g (f 0) 0 L
    (centralVariationField (I := I) f : ℝ → E) (centralVariationField (I := I) f : ℝ → E)) 0 at h
  rw [hW,hc'] at h
  exact h

private theorem second_deriv_intrinsic_zero
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {p : M} (hp : p ∈ U)
    (v : TangentSpace I p) :
    deriv (deriv (f ∘ intrinsicGeodesic (I := I) g hEnorm p v)) 0 =
      hessFun (I := I) g f p v v := by
  let eta : ℝ → M := intrinsicGeodesic (I := I) g hEnorm p v
  have hzero : eta 0 = p := intrinsicGeodesic_zero (I := I) g hEnorm p v
  have hvel : (mfderiv 𝓘(ℝ, ℝ) I eta 0 (1 : ℝ) : E) = (v : E) :=
    intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm p v
  have h := Hessian.deriv2_comp_geo_on (I := I) g hU hf
    (intrinsicGeodesic_contMDiff (I := I) g hEnorm p v)
    (intrinsicGeodesic_isGeodesic (I := I) g hEnorm p v)
    (by simpa only [hzero] using hp : eta 0 ∈ U)
  change deriv (deriv (f ∘ eta)) 0 = hessFun (I := I) g f (eta 0)
    (mfderiv 𝓘(ℝ, ℝ) I eta 0 (1 : ℝ) : E)
    (mfderiv 𝓘(ℝ, ℝ) I eta 0 (1 : ℝ) : E) at h
  rw [hvel, hzero] at h
  exact h


/-- Compare a lower support C − d(·, c(L)) with a variation of the whole segment.
The initial velocity of the variation need not be normal to the ray. -/
theorem index_bound (hn : IsMetricNorm (I := I) (M := M) g)
    {c : ℝ → M} (hc : IsGeodesic (I := I) g c)
    (hu : ∀ t, g.inner (c t) (mfderiv Iᵣ I c t (1:ℝ)) (mfderiv Iᵣ I c t (1:ℝ)) = 1)
    {L : ℝ} (hl : 0 < L) (hd : dist (c 0) (c L) = L)
    {W : ∀ t, TangentSpace I (c t)}
    (hs : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,W t⟩ : TangentBundle I M)))
    (he : W L = 0) (A : ℝ) {S : Set M} (ho : IsOpen S) (hx : c 0 ∈ S)
    (hr : ContMDiffOn I Iᵣ ∞ (fun y => A - dist y (c L)) S) :
    0 ≤ hessFun g (fun y => A - dist y (c L)) (c 0) (W 0) (W 0) +
      indexForm (I := I) g c 0 L W W := by
  obtain ⟨f,hf,h₀,hL,ht,h₂⟩ := trial_second hn hc hl hs he
  obtain ⟨r,hreg,hr'⟩ := exists_smooth_germ ho hx hr
  let β := intrinsicGeodesic g hn (c 0) (W 0)
  have hb : β 0 = c 0 := intrinsicGeodesic_zero g hn _ _
  have hβ : ContMDiff Iᵣ I ∞ β := intrinsicGeodesic_contMDiff g hn _ _
  have ha : ContDiff ℝ ∞ (r ∘ β) := (hreg.comp hβ).contDiff
  let P := halfEnergy g f L
  have hP : Differentiable ℝ P := halfEnergy_differentiable g f L hf
  have hp₀ : P 0 = L / 2 := by
    apply halfEnergy_zero_eq g f L hl.le
    rw [h₀]
    exact fun t _ => hu t
  have hm : IsLocalMin (fun s => (r ∘ β) s + P s) 0 := by
    have hβ₀ : Tendsto β (𝓝 0) (𝓝 (c 0)) := hb ▸ hβ.continuous.continuousAt
    filter_upwards [hr'.comp_tendsto hβ₀] with s h
    have hb' : f s 0 = β s := congrFun ht s
    have h' : dist (β s) (c L) ≤ L / 2 + P s := by
      have k := dist_le hn hl hf s
      rw [hb',hL] at k
      exact k
    simp only [Function.comp_apply,hb,hp₀,hr'.eq_of_nhds,hd,
      show r (β s) = A - dist (β s) (c L) from h]
    linarith only [h']
  have h₁ := ha.differentiable (by simp)
  have hnn := second_derivative_nonneg_of_isLocalMin hm (h₁.add hP)
  have heq : deriv (fun s => (r ∘ β) s + P s) = fun s => deriv (r ∘ β) s + deriv P s :=
    funext fun s => deriv_add (h₁ s) (hP s)
  have dP : HasDerivAt (deriv P) (indexForm (I := I) g c 0 L W W) 0 := by
    have hdp : deriv P = fun s => (1/2:ℝ) * deriv (fun t => curveEnergy (I := I) g (f t) 0 L) s :=
      funext fun s => ((curveEnergy_hasDerivAt (I := I) g f hf 0 L s).const_mul
        (1/2:ℝ)).deriv.trans (congrArg ((1/2:ℝ) * ·) (curveEnergy_hasDerivAt (I := I) g f hf 0 L s).deriv.symm)
    rw [hdp]
    convert h₂.const_mul (1/2:ℝ) using 1
    ring
  have dβ : DifferentiableAt ℝ (deriv (r ∘ β)) 0 :=
    (contDiff_infty_iff_deriv.mp ha).2.differentiable (by simp) 0
  rw [heq,deriv_fun_add dβ dP.differentiableAt,dP.deriv,
    second_deriv_intrinsic_zero g hn isOpen_univ hreg.contMDiffOn (mem_univ _) (W 0),
    hessFun_congr g hr'] at hnn
  exact hnn

end AncientKRF.Sphere.Ray
end
