import KRFRank.LogVariation

/-! # Linearity of the geodesic definition of the Levi form -/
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



theorem TwoDerivs.scale {P : ℝ → ℝ} (hp : TwoDerivs P) (a : ℝ) :
    TwoDerivs (fun s => a * P s) ∧
    deriv (deriv (fun s => a * P s)) 0 = a * deriv (deriv P) 0 := by
  have he : deriv (fun s => a * P s) = fun s => a * deriv P s :=
    funext fun s => ((hp.1 s).hasDerivAt.const_mul a).deriv
  refine ⟨⟨hp.1.const_mul a,?_⟩,?_⟩
  · rw [he]
    exact hp.2.const_mul a
  rw [he]
  exact (hp.2.hasDerivAt.const_mul a).deriv

variable {P Q : M → ℝ}

theorem Regular.linear (hp : Regular hn P) (hq : Regular hn Q) (a b : ℝ) :
    Regular hn (fun x => a * P x + b * Q x) := fun x v =>
  (((hp x v).scale a).1.add ((hq x v).scale b).1).1

theorem second_linear (hp : Regular hn P) (hq : Regular hn Q) (a b : ℝ)
    (x : M) (v : TangentSpace I x) :
    second hn (fun y => a * P y + b * Q y) x v =
      a * second hn P x v + b * second hn Q x v := by
  obtain ⟨ha,he⟩ := (hp x v).scale a
  obtain ⟨hb,hf⟩ := (hq x v).scale b
  exact (ha.add hb).2.trans (congrArg₂ (· + ·) he hf)

theorem levi_linear (hp : Regular hn P) (hq : Regular hn Q) (a b : ℝ) (J : TangentJ I M)
    (x : M) (v : TangentSpace I x) :
    levi hn J (fun y => a * P y + b * Q y) x v =
      a * levi hn J P x v + b * levi hn J Q x v := by
  unfold levi
  rw [second_linear hp hq,second_linear hp hq]
  ring


end AncientKRF.Frankel
end
