import KRFSphere.RayNull
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic

/-! # Quantitative complex Hessian estimate for smooth distance supports -/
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

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative

variable {c : ℝ → M} {V : ∀ t, TangentSpace I (c t)} {J : TangentJ I M}


theorem pair_lower (hn : IsMetricNorm (I := I) (M := M) g)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x)
    (hreg : ContMDiff Iᵣ I ∞ c)
    (hc : IsGeodesic (I := I) g c)
    (hu : ∀ t, g.inner (c t) (mfderiv Iᵣ I c t (1:ℝ)) (mfderiv Iᵣ I c t (1:ℝ)) = 1)
    {L : ℝ} (hl : 0 < L) (hd : dist (c 0) (c L) = L)
    (v : TangentSpace I (c 0))
    (A : ℝ) {S : Set M} (ho : IsOpen S) (hx : c 0 ∈ S)
    (hr : ContMDiffOn I Iᵣ ∞ (fun y => A - dist y (c L)) S) :
    -(2 * g.inner (c 0) v v) / L ≤
      hessFun g (fun y => A - dist y (c L)) (c 0) v v +
        hessFun g (fun y => A - dist y (c L)) (c 0) (J (c 0) v) (J (c 0) v) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ _
  obtain ⟨V,h₀,hs,hp,hv⟩ := parallel g hreg v
  subst v
  let W := fun t => J (c t) (V t)
  have hs' : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,W t⟩ : TangentBundle I M)) :=
    fun t => (Cover.rotate_along hk V t (hs t)).1
  have hp' (t : ℝ) (h : 0 ≤ t) : covDerivAlong (I := I) g c W t = 0 := by
    unfold W
    rw [(Cover.rotate_along hk V t (hs t)).2,hp t h,map_zero]
  have hv' (t : ℝ) (h : 0 ≤ t) : g.inner (c t) (W t) (W t) =
      g.inner (c 0) (W 0) (W 0) := by
    unfold W
    rw [hk.orthogonal,hk.orthogonal,hv t h]
  let K := fun t => -indexFormIntegrand (I := I) g c V V t +
    -indexFormIntegrand (I := I) g c W W t
  have hK (t : ℝ) (h : 0 ≤ t) : K t =
      bisec (paperRm g (c t)) (J (c t)) (mfderiv Iᵣ I c t (1:ℝ)) (V t) :=
    pair_value hk rfl (hp t h) (hp' t h)
  have hn' (t : ℝ) (h : 0 ≤ t) : 0 ≤ K t := by
    rw [hK t h]
    exact (complexBK_iff (hk.identities _)).mp (hb _) _ _
  have hi (X : ∀ t, TangentSpace I (c t))
      (h : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,X t⟩ : TangentBundle I M))) :
      IntervalIntegrable (fun t => (1-t/L)^2 * -indexFormIntegrand (I := I) g c X X t)
        volume 0 L :=
    ((Continuous.continuousOn (by fun_prop : Continuous (fun t : ℝ => (1-t/L)^2))).mul
      (continuous_index hn h L).neg).intervalIntegrable_of_Icc hl.le
  have hi' : 0 ≤ ∫ t in (0:ℝ)..L, (1-t/L)^2 * K t :=
    intervalIntegral.integral_nonneg hl.le fun t h => mul_nonneg (sq_nonneg _) (hn' t h.1)
  unfold K at hi'
  simp only [mul_add] at hi'
  rw [intervalIntegral.integral_add (hi V hs) (hi W hs')] at hi'
  have h₁ := weighted hn hc hu hl hd hs hp hv A ho hx hr
  have h₂ := weighted hn hc hu hl hd hs' hp' hv' A ho hx hr
  unfold W at h₂ hi'
  rw [hk.orthogonal] at h₂
  rw [neg_div,mul_div_assoc]
  linarith only [hi',h₁,h₂]

theorem ray_lower (hn : IsMetricNorm (I := I) (M := M) g)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x)
    {x : M} {u : TangentSpace I x} (hu : g.inner x u u = 1)
    (hi : Isometry (fun s : ℝ≥0 => intrinsicGeodesic g hn x u (s:ℝ)))
    {L : ℝ} (hl : 0 < L) (v : TangentSpace I x)
    (A : ℝ) {S : Set M} (ho : IsOpen S) (hx : x ∈ S)
    (hr : ContMDiffOn I Iᵣ ∞ (fun y => A - dist y (intrinsicGeodesic g hn x u L)) S) :
    -(2 * g.inner x v v) / L ≤
      hessFun g (fun y => A - dist y (intrinsicGeodesic g hn x u L)) x v v +
      hessFun g (fun y => A - dist y (intrinsicGeodesic g hn x u L)) x (J x v) (J x v) := by
  let γ := intrinsicGeodesic g hn x u
  have h₀ : γ 0 = x := intrinsicGeodesic_zero g hn _ _
  have hd : dist (γ 0) (γ L) = L := by
    have h : dist (γ 0) (γ L) = |(0:ℝ)-L| := hi.dist_eq 0 ⟨L,hl.le⟩
    rwa [zero_sub,abs_neg,abs_of_pos hl] at h
  have h := pair_lower hn hk hb (intrinsicGeodesic_contMDiff g hn x u)
    (intrinsicGeodesic_isGeodesic g hn x u)
    (fun t => (Exponential.intrinsicGeodesic_speedSq_eq g hn x u t).trans hu)
    hl hd (v:E) A ho (by rw [intrinsicGeodesic_zero]; exact hx) hr
  rw [intrinsicGeodesic_zero] at h
  exact h

end AncientKRF.Sphere.Ray
end
