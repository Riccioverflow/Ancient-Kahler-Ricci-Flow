import KRFRank.LogVariation

/-! # The index density for a moving complex line -/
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



def LowerBK (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (b : ℝ) : Prop :=
  ∀ x u v, g.inner x u u = 1 →
    b * g.inner x v v ≤ bisec (paperRm g x) (J x) u v

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle fun x : M => TangentSpace I x] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E fun x : M => TangentSpace I x] in
theorem pair_density (h : Closest g A B c L) (hk : IsKahler g J)
    {t a : ℝ} (hs : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,V t⟩ : TangentBundle I M)))
    (hp : covDerivAlong (I := I) g c V t = a • vel t) :
    indexFormIntegrand (I := I) g c V V t +
      indexFormIntegrand (I := I) g c (fun s => J (c s) (V s)) (fun s => J (c s) (V s)) t =
      2*a^2 - bisec (paperRm g (c t)) (J (c t)) (vel t) (V t) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ _
  have hi := hk.identities (c t)
  have e (u v : TangentSpace I (c t)) : paperRm g (c t) u v u v =
      g.inner (c t) (riemannOp (leviCivitaConnection g) (c t) v u u) v := by
    rw [hi.skew u v,paperRm,neg_neg,eq_inner_riem,g.symm]
  rw [hi.b_sectional,e,e]
  unfold indexFormIntegrand
  simp only [(Cover.rotate_along hk V t (hs t)).2,hk.orthogonal,hp,
    map_smul,smul_apply,smul_eq_mul,h.unit]
  ring

variable {P Q : M → ℝ}

theorem Closest.log_pair (h : Closest g A B c L) (hk : IsKahler g J)
    (hm : IsLocalMin (logCost P Q) (c 0,c L)) (hp : Regular hn P) (hq : Regular hn Q)
    (hs : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,V t⟩ : TangentBundle I M))) :
    4 * (g.inner (c L) (V L) (vel L) - g.inner (c 0) (V 0) (vel 0))^2 ≤
    2 * L * (indexForm (I := I) g c 0 L V V +
      indexForm (I := I) g c 0 L (fun t => J (c t) (V t)) (fun t => J (c t) (V t))) +
      L^2 * (levi hn J P (c 0) (V 0) + levi hn J Q (c L) (V L)) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ _
  let W := fun t => J (c t) (V t)
  have hw : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,W t⟩ : TangentBundle I M)) :=
    fun t => (Cover.rotate_along hk V t (hs t)).1
  have he := (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (sq_nonneg _)).trans
    (h.log_variation hm hp hq hw)
  unfold levi
  unfold W at he
  linarith only [he,h.log_variation hm hp hq hs]


end AncientKRF.Frankel
end
