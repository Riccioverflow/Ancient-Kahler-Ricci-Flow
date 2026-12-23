import KRFRank.LogTest

/-! # Endpoint terms in the second variation of log squared distance -/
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

namespace AncientKRF.Frankel
open Sphere.Ray
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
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

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative


variable {c : ℝ → M} {L : ℝ} {V : ∀ t, TangentSpace I (c t)} {J : TangentJ I M}
  {hn : IsMetricNorm (I := I) (M := M) g} {A B : Set M}
local notation "vel" => fun t : ℝ => mfderiv Iᵣ I c t (1:ℝ)



variable {P Q : M → ℝ}

def logCost (P Q : M → ℝ) (z : M × M) : ℝ :=
  Real.log (dist z.1 z.2 ^ 2) + (P z.1 + Q z.2)

def second (hn : IsMetricNorm (I := I) (M := M) g) (P : M → ℝ)
    (x : M) (v : TangentSpace I x) : ℝ :=
  deriv (deriv (P ∘ intrinsicGeodesic g hn x v)) 0

def Regular (hn : IsMetricNorm (I := I) (M := M) g) (P : M → ℝ) : Prop :=
  ∀ x v, TwoDerivs (P ∘ intrinsicGeodesic g hn x v)

def levi (hn : IsMetricNorm (I := I) (M := M) g) (J : TangentJ I M)
    (P : M → ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  second hn P x v + second hn P x (J x v)

omit [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem Closest.first_energy (h : Closest g A B c L)
    {f : ℝ → ℝ → M} (hf : Coordinates.IsSmoothVariation (I := I) f) (hc : f 0 = c)
    (hV : @Eq (ℝ → E) (centralVariationField (I := I) f) V) :
    deriv (fun s => curveEnergy (I := I) g (f s) 0 L) 0 =
      2 * (g.inner (c L) (V L) (vel L) - g.inner (c 0) (V 0) (vel 0)) := by
  have hh := firstVariation_curveEnergy_freeEndpoints_of_unitSpeed g f L hf h.positive
    (by rw [hc]; exact fun t _ => h.unit t)
  have ha' (t : ℝ) : covDerivAlong (I := I) g c vel t = 0 :=
    covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two g c t
      (h.smooth.contMDiffAt.of_le (by decide)) (h.geodesic t)
  rw [hh.deriv]
  change 2 * ((g.inner (f 0 L) ((centralVariationField (I := I) f : ℝ → E) L)
      (mfderiv Iᵣ I (f 0) L (1:ℝ)) -
    g.inner (f 0 0) ((centralVariationField (I := I) f : ℝ → E) 0)
      (mfderiv Iᵣ I (f 0) 0 (1:ℝ))) -
    ∫ t in (0:ℝ)..L, g.inner (f 0 t) ((centralVariationField (I := I) f : ℝ → E) t)
      (covDerivAlong (I := I) g (f 0) (fun s => mfderiv Iᵣ I (f 0) s (1:ℝ)) t)) = 2 * _
  rw [hV,hc]
  simp only [ha',map_zero,intervalIntegral.integral_zero,sub_zero]

theorem Closest.log_variation (h : Closest g A B c L)
    (hm : IsLocalMin (logCost P Q) (c 0,c L))
    (hp : Regular hn P) (hq : Regular hn Q)
    (hs : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,V t⟩ : TangentBundle I M))) :
    4 * (g.inner (c L) (V L) (vel L) - g.inner (c 0) (V 0) (vel 0))^2 ≤
    2 * L * indexForm (I := I) g c 0 L V V +
      L^2 * (second hn P (c 0) (V 0) + second hn Q (c L) (V L)) := by
  obtain ⟨f,hf,hc,_,hgeo,hV⟩ := trial hn hs
  let e := fun s => curveEnergy (I := I) g (f s) 0 L
  have he : Differentiable ℝ e :=
    fun s => (curveEnergy_hasDerivAt (I := I) g f hf 0 L s).differentiableAt
  have hz : e 0 = L := by
    have h' : halfEnergy g f L 0 = L / 2 := by
      apply halfEnergy_zero_eq g f L h.positive.le
      rw [hc]
      exact fun t _ => h.unit t
    change 1/2 * e 0 = L/2 at h'
    linarith only [h']
  have hb (t : ℝ) : HasGeodesicEquationAt (I := I) g (fun s => f s t) 0 := by
    rw [hgeo]
    exact intrinsicGeodesic_isGeodesic g hn _ _ _
  have h₂ := secondVariation_curveEnergy_geodesicEndpoints g f L hf h.positive
    (hc ▸ h.geodesic.isGeodesicOn _) (hb 0) (hb L)
  change HasDerivAt (deriv e) (2 * indexForm (I := I) g (f 0) 0 L
    (centralVariationField (I := I) f : ℝ → E) (centralVariationField (I := I) f : ℝ → E)) 0 at h₂
  rw [hV,hc] at h₂
  have h₁ := (he 0).hasDerivAt
  unfold e at h₁
  rw [h.first_energy hf hc hV] at h₁
  obtain ⟨hr,ha⟩ := (hp _ (V 0)).add (hq _ (V L))
  unfold second
  rw [← ha]
  apply log_test h.positive hz he h₁ h₂ hr
  let z := fun s => (f s 0,f s L)
  have ht : Tendsto z (𝓝 0) (𝓝 (c 0,c L)) := by
    have hx (t : ℝ) : Tendsto (fun s => f s t) (𝓝 0) (𝓝 (c t)) := by
      have ht' := (intrinsicGeodesic_contMDiff g hn (c t) (V t)).continuous.continuousAt (x := 0)
      rw [hgeo]
      simpa only [ContinuousAt,intrinsicGeodesic_zero] using ht'
    exact (hx 0).prodMk_nhds (hx L)
  have hd := h.shortest _ h.left _ h.right
  have hd' : ∀ᶠ s in 𝓝 (0:ℝ), 0 < dist (f s 0) (f s L) :=
    ((continuous_fst.dist continuous_snd).continuousAt.tendsto.comp ht).eventually
      (lt_mem_nhds (h.positive.trans_le hd))
  filter_upwards [ht.eventually hm,hd'] with s hs' hpos
  have hu := riemannianEDistOf_sq_le_variation_energy g f L s hf h.positive.le
  rw [riemannianEDistOf_eq_riemannianEDist g hn,← IsRiemannianManifold.out,
    edist_dist,ENNReal.toReal_ofReal dist_nonneg] at hu
  have hlt := Real.log_le_log (sq_pos_of_pos hpos) hu
  have hlo := Real.log_le_log (mul_pos h.positive h.positive)
    (show L*L ≤ dist (c 0) (c L)^2 by simpa only [sq] using mul_self_le_mul_self h.positive.le hd)
  simp only [Function.comp_apply,hz,intrinsicGeodesic_zero,← congrFun (hgeo 0) s,
    ← congrFun (hgeo L) s]
  exact (add_le_add_left hlo (P (c 0) + Q (c L))).trans
    (le_trans (show logCost P Q (c 0,c L) ≤ logCost P Q (z s) from hs')
      (add_le_add_left hlt _))


end AncientKRF.Frankel
end
