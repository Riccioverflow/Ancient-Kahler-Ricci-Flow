import KRFSphere.Weighted
import KRFSphere.RayField
import KRFCover.Rotate

/-! # Adding the index estimates on a complex line -/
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


omit [RiemannianBundle (fun x : M => TangentSpace I x)] [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem pair_value (hk : IsKahler g J)
    {W : ∀ t, TangentSpace I (c t)}
    {t : ℝ} (hw : W t = J (c t) (V t)) (hp : covDerivAlong (I := I) g c V t = 0)
    (hp' : covDerivAlong (I := I) g c W t = 0) :
    -indexFormIntegrand (I := I) g c V V t + -indexFormIntegrand (I := I) g c W W t =
      bisec (paperRm g (c t)) (J (c t)) (mfderiv Iᵣ I c t (1:ℝ)) (V t) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ _
  have h := hk.identities (c t)
  have e (u v : TangentSpace I (c t)) : paperRm g (c t) u v u v =
      g.inner (c t) (riemannOp (leviCivitaConnection g) (c t) v u u) v := by
    rw [h.skew u v,paperRm,neg_neg,eq_inner_riem,g.symm]
  rw [h.b_sectional,e,e]
  unfold indexFormIntegrand
  simp only [hp,hp',hw,map_zero,zero_sub,neg_neg]

theorem weighted_pair (hn : IsMetricNorm (I := I) (M := M) g)
    (hc : IsGeodesic (I := I) g c)
    (hu : ∀ t, g.inner (c t) (mfderiv Iᵣ I c t (1:ℝ)) (mfderiv Iᵣ I c t (1:ℝ)) = 1)
    {L : ℝ} (hl : 0 < L) (hd : dist (c 0) (c L) = L)
    {W : ∀ t, TangentSpace I (c t)}
    (hs : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,V t⟩ : TangentBundle I M)))
    (hp : ∀ t : ℝ, 0 ≤ t → covDerivAlong (I := I) g c V t = 0)
    (hv : ∀ t : ℝ, 0 ≤ t → g.inner (c t) (V t) (V t) = g.inner (c 0) (V 0) (V 0))
    (hs' : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,W t⟩ : TangentBundle I M)))
    (hp' : ∀ t : ℝ, 0 ≤ t → covDerivAlong (I := I) g c W t = 0)
    (hv' : ∀ t : ℝ, 0 ≤ t → g.inner (c t) (W t) (W t) = g.inner (c 0) (W 0) (W 0))
    (A : ℝ) {S : Set M} (ho : IsOpen S) (hx : c 0 ∈ S)
    (hr : ContMDiffOn I Iᵣ ∞ (fun y => A - dist y (c L)) S)
    (ht : hessFun g (fun y => A - dist y (c L)) (c 0) (V 0) (V 0) +
      hessFun g (fun y => A - dist y (c L)) (c 0) (W 0) (W 0) ≤ 0) :
    (∫ t in (0:ℝ)..L, (1-t/L)^2 * (-indexFormIntegrand (I := I) g c V V t +
      -indexFormIntegrand (I := I) g c W W t)) ≤
        (g.inner (c 0) (V 0) (V 0) + g.inner (c 0) (W 0) (W 0)) / L := by
  have hi (X : ∀ t, TangentSpace I (c t))
      (h : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,X t⟩ : TangentBundle I M))) :
      IntervalIntegrable (fun t => (1-t/L)^2 * -indexFormIntegrand (I := I) g c X X t)
        volume 0 L :=
    ((Continuous.continuousOn (by fun_prop : Continuous (fun t : ℝ => (1-t/L)^2))).mul
      (continuous_index hn h L).neg).intervalIntegrable_of_Icc hl.le
  simp only [mul_add]
  rw [intervalIntegral.integral_add (hi V hs) (hi W hs'),add_div]
  linarith only [ht,weighted hn hc hu hl hd hs hp hv A ho hx hr,
    weighted hn hc hu hl hd hs' hp' hv' A ho hx hr]

end AncientKRF.Sphere.Ray
end
