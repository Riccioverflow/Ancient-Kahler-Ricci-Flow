import KRFSphere.TrialGain

/-! # Individual real sectional curvatures vanish along a supporting ray -/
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


theorem field_nonpos (hn : IsMetricNorm (I := I) (M := M) g)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x)
    (hc : IsGeodesic (I := I) g c)
    (hu : ∀ t, g.inner (c t) (mfderiv Iᵣ I c t (1:ℝ)) (mfderiv Iᵣ I c t (1:ℝ)) = 1)
    (hd : ∀ L : ℝ, 0 < L → dist (c 0) (c L) = L)
    (hs : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,V t⟩ : TangentBundle I M)))
    (hp : ∀ t : ℝ, 0 ≤ t → covDerivAlong (I := I) g c V t = 0)
    (hv : ∀ t : ℝ, 0 ≤ t → g.inner (c t) (V t) (V t) = g.inner (c 0) (V 0) (V 0))
    (ht : ∀ L : ℝ, 0 < L → ∃ A : ℝ, ∃ S : Set M,
      IsOpen S ∧ c 0 ∈ S ∧ ContMDiffOn I Iᵣ ∞ (fun y => A - dist y (c L)) S ∧
      hessFun g (fun y => A - dist y (c L)) (c 0) (V 0) (V 0) +
        hessFun g (fun y => A - dist y (c L)) (c 0) (J (c 0) (V 0)) (J (c 0) (V 0)) ≤ 0) :
    ∀ t : ℝ, 0 ≤ t →
      paperRm g (c t) (mfderiv Iᵣ I c t (1:ℝ)) (V t) (mfderiv Iᵣ I c t (1:ℝ)) (V t) ≤ 0 := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ _
  let W := fun t => J (c t) (V t)
  have hs' : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,W t⟩ : TangentBundle I M)) :=
    fun t => (Cover.rotate_along hk V t (hs t)).1
  have hp' (t : ℝ) (h : 0 ≤ t) : covDerivAlong (I := I) g c W t = 0 := by
    unfold W
    rw [(Cover.rotate_along hk V t (hs t)).2,hp t h,map_zero]
  have hv' (t : ℝ) (h : 0 ≤ t) : g.inner (c t) (W t) (W t) =
      g.inner (c 0) (V 0) (V 0) := by
    unfold W
    rw [hk.orthogonal,hv t h]
  let K := fun t => -indexFormIntegrand (I := I) g c V V t
  have hc' (L : ℝ) : ContinuousOn K (Icc 0 L) := (continuous_index hn hs L).neg
  have hK (t : ℝ) (h : 0 ≤ t) : 0 ≤ K t + -indexFormIntegrand (I := I) g c W W t := by
    unfold K
    rw [pair_value hk (show W t = _ from rfl) (hp t h) (hp' t h)]
    exact (complexBK_iff (hk.identities _)).mp (hb _) _ _
  intro t h
  have he : paperRm g (c t) (mfderiv Iᵣ I c t (1:ℝ)) (V t)
      (mfderiv Iᵣ I c t (1:ℝ)) (V t) = K t := by
    rw [(hk.identities (c t)).skew _ (V t),paperRm,neg_neg,eq_inner_riem,g.symm]
    unfold K indexFormIntegrand
    simp only [hp t h,map_zero,zero_sub,neg_neg]
  rw [he]
  refine nonpos_of_gain hc' (B := g.inner (c 0) (V 0) (V 0)) ?_ t h
  intro ψ hψ hz ε L hl hL
  obtain ⟨A,S,ho,hx,hr,he'⟩ := ht L hl
  exact gain_bound hn hc hu hl (hd L hl) hs hp hv hs' hp' hv' A ho hx hr he' hK hψ hz hL ε

end AncientKRF.Sphere.Ray
end
