import KRFRank.HeightNeighborhood
import DifferentialGeometry.Geometry.Metric.CurveEnergy
import KRFRank.EntropyTest

/-! # A one-step squared displacement bound by the rise in potential -/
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

namespace AncientKRF.Soliton.Hamiltonian
open TwoPlanes Sphere.Dolbeault Frankel
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative



variable {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {hn : IsMetricNorm (I := 𝓘(ℝ,E)) (M := M) g} {i : M → M} {x : M}
local notation "I₁" => 𝓘(ℝ,E)
local notation "V" => (TangentSpace I₁ : M → Type _)
local notation "SF" => C^∞⟮I₁,M;ℝ⟯
local notation "Rk" => Module.finrank ℝ E

variable [CompleteSpace E] [CompactSpace M]

open EntropyRigidity

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompleteSpace M]
  [RiemannianBundle fun x : M => TangentSpace 𝓘(ℝ,E) x] [IsRiemannianManifold 𝓘(ℝ,E) M]
  [IsContinuousRiemannianBundle E fun x : M => TangentSpace 𝓘(ℝ,E) x] in
theorem rise_energy (g : SmoothRiemannianMetric I₁ M) (f : SF) (y : M) :
    curveEnergy g (fun t => rise g f t y) 0 1 = f (rise g f 1 y) - f y := by
  have hc := (gradSq_cont g f.contMDiff).comp (orbit_smooth g f y).continuous
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => f (rise g f t y)) (f' := fun t => gradSq g f (rise g f t y))
    (a := 0) (b := 1) (fun s _ => rise_deriv g f y s) (hc.intervalIntegrable 0 1)
  unfold curveEnergy
  simp only [rise_velocity]
  rw [rise_zero] at hh
  exact hh

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E fun x : M => TangentSpace 𝓘(ℝ,E) x] in
theorem rise_distance (hn : IsMetricNorm (I := I₁) (M := M) g) (f : SF) (y : M) :
    dist y (rise g f 1 y)^2 ≤ f (rise g f 1 y) - f y := by
  have hd : ContMDiffOn Iᵣ I₁ 1 (fun t => rise g f t y) (Icc 0 1) :=
    ((orbit_smooth g f y).of_le (by simp)).contMDiffOn
  have he := DifferentialGeometry.Geometry.Metric.riemannianEDistOf_toReal_sq_le_curveEnergy g
    zero_le_one hd (integrableOn_inner_mfderiv_self_of_contMDiffOn g hd)
  rw [riemannianEDistOf_eq_riemannianEDist g hn,← IsRiemannianManifold.out,
    edist_dist,ENNReal.toReal_ofReal dist_nonneg,sub_zero,one_mul,rise_energy,rise_zero] at he
  exact he


end AncientKRF.Soliton.Hamiltonian
end
