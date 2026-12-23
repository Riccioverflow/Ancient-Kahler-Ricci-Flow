import KRFRank.ClosestPair

/-! # Parallel complex lines cannot stay tangent at both ends -/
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


theorem Closest.no_line (h : Closest g A B c L) (hk : IsKahler g J)
    (hb : TwoPlanes.StrictBK g J)
    (hs : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,V t⟩ : TangentBundle I M)))
    (hp : ∀ t : ℝ, 0 ≤ t → covDerivAlong (I := I) g c V t = 0)
    (hv : ∀ t : ℝ, 0 ≤ t → g.inner (c t) (V t) (V t) = g.inner (c 0) (V 0) (V 0))
    (ha : AlongSet g hn A (c 0) (V 0)) (ha' : AlongSet g hn A (c 0) (J (c 0) (V 0)))
    (hd : AlongSet g hn B (c L) (V L)) (hd' : AlongSet g hn B (c L) (J (c L) (V L))) :
    V 0 = 0 := by
  by_contra hne
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ _
  let W := fun t => J (c t) (V t)
  have hs' : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,W t⟩ : TangentBundle I M)) :=
    fun t => (Cover.rotate_along hk V t (hs t)).1
  have hp' (t : ℝ) (ht : 0 ≤ t) : covDerivAlong (I := I) g c W t = 0 := by
    unfold W
    rw [(Cover.rotate_along hk V t (hs t)).2,hp t ht,map_zero]
  let K := fun t => -indexFormIntegrand (I := I) g c V V t +
    -indexFormIntegrand (I := I) g c W W t
  have hK (t : ℝ) (ht : t ∈ Ioo 0 L) : 0 < K t := by
    have he : K t = bisec (paperRm g (c t)) (J (c t)) (vel t) (V t) :=
      pair_value hk rfl (hp t ht.1.le) (hp' t ht.1.le)
    rw [he]
    apply hb
    · intro hz
      change mfderiv Iᵣ I c t (1:ℝ) = 0 at hz
      have hu := h.unit t
      rw [hz,map_zero] at hu
      exact zero_ne_one hu
    intro hz
    have hu := hv t ht.1.le
    rw [hz,map_zero] at hu
    exact (g.pos _ _ hne).ne hu
  have hi : IntervalIntegrable (fun t => -indexFormIntegrand (I := I) g c V V t) volume 0 L :=
    (continuous_index hn hs L).neg.intervalIntegrable_of_Icc (μ := volume) h.positive.le
  have hi' : IntervalIntegrable (fun t => -indexFormIntegrand (I := I) g c W W t) volume 0 L :=
    (continuous_index hn hs' L).neg.intervalIntegrable_of_Icc (μ := volume) h.positive.le
  have hx : 0 < ∫ t in (0:ℝ)..L, K t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hi.add hi') hK h.positive
  have h₁ := h.index_nonneg hs ha hd
  have h₂ := h.index_nonneg hs' ha' hd'
  unfold K at hx
  rw [intervalIntegral.integral_add hi hi',intervalIntegral.integral_neg,
    intervalIntegral.integral_neg] at hx
  unfold indexForm at h₁ h₂
  linarith only [hx,h₁,h₂]

end AncientKRF.Frankel
end
