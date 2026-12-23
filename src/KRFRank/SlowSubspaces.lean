import KRFRank.ShortAscent
import KRFRank.LocalSlow
import KRFRank.SlowFailure

/-! # Uniform control near each critical set excludes overlapping indices -/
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

variable [ConnectedSpace M] {S : Set M} {d : ℝ} {k : ℕ}

omit [CompleteSpace M]
  [IsContinuousRiemannianBundle E fun x : M => TangentSpace 𝓘(ℝ,E) x] in
theorem CriticalSubset.slow_near (h : CriticalSubset g f S d k)
    (hn : IsMetricNorm (I := I₁) (M := M) g) (hcomplete : RiemannianMetricComplete g)
    (hk : IsKahler g J) (hs : HolField g J (gradG g f)) (hc : Controlled g f) :
    SlowNear g f k S := by
  apply h.slow_global hn hc
  intro p hp
  obtain ⟨φ,hφ⟩ := radial_chart hcomplete p
  obtain ⟨ψ,hψ⟩ := rise_chart hφ (h.stationary p hp)
  exact hψ.locally_slow hk hs hc h hp

variable [T2Space (TangentBundle 𝓘(ℝ,E) M)]

theorem Overlap.contradiction (h : Overlap g J f)
    (hn : IsMetricNorm (I := I₁) (M := M) g) (hc : RiemannianMetricComplete g) : False := by
  obtain ⟨F,S,d,k,hs,ht,hS,hfail⟩ := h.slow_failure hn hc
  exact hfail (hS.slow_near hn hc h.kahler hs ht)


end AncientKRF.Soliton.Hamiltonian
end
