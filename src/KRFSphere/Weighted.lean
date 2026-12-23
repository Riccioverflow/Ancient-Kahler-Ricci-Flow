import KRFSphere.IndexBound

/-! # A decreasing linear weight along the ray -/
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

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative

variable {c : ℝ → M} {V : ∀ t, TangentSpace I (c t)} {L : ℝ}

omit [RiemannianBundle (fun x : M => TangentSpace I x)] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem weighted_value (g : SmoothRiemannianMetric I M)
    (hs : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,V t⟩ : TangentBundle I M)))
    {t : ℝ} (hp : covDerivAlong (I := I) g c V t = 0)
    (L : ℝ) :
    indexFormIntegrand (I := I) g c (fun s => (1-s/L) • V s)
      (fun s => (1-s/L) • V s) t =
        (1 / L)^2 * g.inner (c t) (V t) (V t) +
          (1-t/L)^2 * indexFormIntegrand (I := I) g c V V t := by
  have hd := (contMDiffAt_tangentField_iff (V := V) |>.mp (hs t)).2.differentiableAt (by simp)
  have hr : HasDerivAt (fun s : ℝ => 1-s/L) (-(1/L)) t :=
    ((hasDerivAt_id' t).div_const L).const_sub 1
  have h := covDerivAlong_smulFun g c _ V t hr.differentiableAt hd
  rw [hr.deriv,hp,smul_zero,add_zero] at h
  unfold indexFormIntegrand
  simp only [h,hp,map_zero,map_smul,smul_apply,smul_eq_mul]
  ring

theorem weighted (hn : IsMetricNorm (I := I) (M := M) g)
    (hc : IsGeodesic (I := I) g c)
    (hu : ∀ t, g.inner (c t) (mfderiv Iᵣ I c t (1:ℝ)) (mfderiv Iᵣ I c t (1:ℝ)) = 1)
    (hl : 0 < L) (hd : dist (c 0) (c L) = L)
    (hs : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,V t⟩ : TangentBundle I M)))
    (hp : ∀ t : ℝ, 0 ≤ t → covDerivAlong (I := I) g c V t = 0)
    (hv : ∀ t : ℝ, 0 ≤ t → g.inner (c t) (V t) (V t) = g.inner (c 0) (V 0) (V 0))
    (A : ℝ) {S : Set M} (ho : IsOpen S) (hx : c 0 ∈ S)
    (hr : ContMDiffOn I Iᵣ ∞ (fun y => A - dist y (c L)) S) :
    (∫ t in (0:ℝ)..L, (1-t/L)^2 * -indexFormIntegrand (I := I) g c V V t) ≤
      hessFun g (fun y => A - dist y (c L)) (c 0) (V 0) (V 0) +
        g.inner (c 0) (V 0) (V 0) / L := by
  let W := fun t : ℝ => (1-t/L) • V t
  have hw : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,W t⟩ : TangentBundle I M)) :=
    (contMDiff_const.sub (contMDiff_id.div_const L)).smul_bundle hs
  have he : W L = 0 := by simp [W,hl.ne']
  have he' : W 0 = V 0 := by simp [W]
  have h := index_bound hn hc hu hl hd hw he A ho hx hr
  rw [he'] at h
  let K := fun t : ℝ => (1-t/L)^2 * -indexFormIntegrand (I := I) g c V V t
  let B := g.inner (c 0) (V 0) (V 0)
  have hi : IntervalIntegrable K volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hl.le]
    exact Continuous.continuousOn (by fun_prop : Continuous (fun t : ℝ => (1-t/L)^2)) |>.mul
      (continuous_index hn hs L).neg
  have hj : indexForm (I := I) g c 0 L W W = B / L - ∫ t in (0:ℝ)..L, K t := by
    calc
      _ = ∫ t in (0:ℝ)..L, ((1/L)^2 * B - K t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hl.le] at ht
        unfold W K B
        rw [weighted_value g hs (hp t ht.1),hv t ht.1]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
          intervalIntegral.integral_const,smul_eq_mul]
        field_simp
        ring
  rw [hj] at h
  change (∫ t in (0:ℝ)..L, K t) ≤ _ + B / L
  linarith only [h]

end AncientKRF.Sphere.Ray
end
