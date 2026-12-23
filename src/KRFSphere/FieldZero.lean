import KRFSphere.RealField

/-! # Vanishing on the whole mixed block of a Kähler plane along a ray -/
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


theorem field_zero (hn : IsMetricNorm (I := I) (M := M) g)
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
      paperRm g (c t) (mfderiv Iᵣ I c t (1:ℝ)) (V t) (mfderiv Iᵣ I c t (1:ℝ)) (V t) = 0 := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ _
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
  have hn₁ := field_nonpos hn hk hb hc hu hd hs hp hv ht
  have hn₂ := field_nonpos hn hk hb hc hu hd hs' hp' hv' (by
    intro L hL
    obtain ⟨A,S,ho,hx,hr,he⟩ := ht L hL
    refine ⟨A,S,ho,hx,hr,?_⟩
    unfold W
    simp only [hk.square,map_neg,LinearMap.neg_apply,neg_neg]
    rwa [add_comm])
  intro t h
  have hb' := (complexBK_iff (hk.identities _)).mp (hb (c t))
    (mfderiv Iᵣ I c t (1:ℝ)) (V t)
  rw [(hk.identities _).b_sectional] at hb'
  unfold W at hn₂
  linarith only [hn₁ t h,hn₂ t h,hb']

end AncientKRF.Sphere.Ray
end
