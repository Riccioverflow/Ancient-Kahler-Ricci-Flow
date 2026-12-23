import KRFSphere.FieldZero

/-! # The cross term in the real Jacobi form on a complex line -/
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


section
variable {D : Type*} [AddCommGroup D] [Module ℝ D]

def RealNull (T : D → D → D → D → ℝ) (A : D →ₗ[ℝ] D) (u v : D) : Prop :=
  bisec T A u v = 0 ∧ T u v u v = 0 ∧ T u v u (A v) = 0

theorem realNull_of_three {T : D → D → D → D → ℝ} {A : D →ₗ[ℝ] D}
    (h : KahlerIdentities T A) {u v : D}
    (hb : bisec T A u v = 0) (hv : T u v u v = 0)
    (ha : T u (v+A v) u (v+A v) = 0) : RealNull T A u v := by
  refine ⟨hb,hv,?_⟩
  rw [h.b_sectional] at hb
  rw [h.add₂,h.pair u v,h.pair u (A v) u (v+A v),h.add₂,h.add₂,
    h.pair u (A v) u v] at ha
  linarith only [hb,ha]

end

theorem field_mixed (hn : IsMetricNorm (I := I) (M := M) g)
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
        hessFun g (fun y => A - dist y (c L)) (c 0) (J (c 0) (V 0)) (J (c 0) (V 0)) ≤ 0)
    (hv₀ : ∀ t : ℝ, 0 ≤ t → bisec (paperRm g (c t)) (J (c t))
      (mfderiv Iᵣ I c t (1:ℝ)) (V t) = 0) :
    ∀ t : ℝ, 0 ≤ t → RealNull (paperRm g (c t)) (J (c t))
      (mfderiv Iᵣ I c t (1:ℝ)) (V t) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ _
  let W := fun t => J (c t) (V t)
  have hs' : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,W t⟩ : TangentBundle I M)) :=
    fun t => (Cover.rotate_along hk V t (hs t)).1
  have hp' (t : ℝ) (h : 0 ≤ t) : covDerivAlong (I := I) g c W t = 0 := by
    unfold W
    rw [(Cover.rotate_along hk V t (hs t)).2,hp t h,map_zero]
  let X := fun t => V t + W t
  have ha : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,X t⟩ : TangentBundle I M)) := by
    intro t
    obtain ⟨h,hv'⟩ := (contMDiffAt_tangentField_iff (V := V)).mp (hs t)
    refine (contMDiffAt_tangentField_iff (V := X)).mpr ⟨h,?_⟩
    unfold X
    rw [chartRepAt_add]
    exact hv'.add ((contMDiffAt_tangentField_iff (V := W)).mp (hs' t)).2
  have hpa (t : ℝ) (h : 0 ≤ t) : covDerivAlong (I := I) g c X t = 0 := by
    unfold X
    have h₁ := (contMDiffAt_tangentField_iff (V := V) |>.mp (hs t)).2.differentiableAt (by simp)
    have h₂ := (contMDiffAt_tangentField_iff (V := W) |>.mp (hs' t)).2.differentiableAt (by simp)
    rw [covDerivAlong_add g c V W t h₁ h₂,hp t h,hp' t h,zero_add]
  have hva (t : ℝ) (h : 0 ≤ t) : g.inner (c t) (X t) (X t) =
      g.inner (c 0) (X 0) (X 0) := by
    have he (s : ℝ) : g.inner (c s) (X s) (X s) = 2 * g.inner (c s) (V s) (V s) := by
      have e := hk.orthogonal (c s) (V s) (W s)
      unfold W at e
      rw [hk.square,map_neg] at e
      unfold X W
      simp only [map_add,add_apply,hk.orthogonal]
      linarith only [e]
    rw [he,he,hv t h]
  have hza := field_zero hn hk hb hc hu hd ha hpa hva (by
    intro L hL
    obtain ⟨A,S,ho,hx,hr,he⟩ := ht L hL
    refine ⟨A,S,ho,hx,hr,?_⟩
    unfold X W
    simp only [map_add,hk.square,map_neg,LinearMap.add_apply,LinearMap.neg_apply]
    linarith only [he])
  intro t h
  exact realNull_of_three (hk.identities _) (hv₀ t h)
    (field_zero hn hk hb hc hu hd hs hp hv ht t h) (hza t h)

end AncientKRF.Sphere.Ray
end
