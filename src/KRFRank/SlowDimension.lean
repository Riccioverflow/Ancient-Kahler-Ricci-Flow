import KRFRank.FlowPenalty
import KRFRank.SignedHamiltonian

/-! # Index inequality for two controlled terminal differentials -/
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


variable [T2Space (TangentBundle 𝓘(ℝ,E) M)] [ConnectedSpace M]

theorem slow_sum_lt (hn : IsMetricNorm (I := I₁) (M := M) g)
    (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    {f₁ f₂ : SF} (h₁ : HolField g J (gradG g f₁)) (h₂ : HolField g J (gradG g f₂))
    {k l : ℕ} {x y : M} {C b r m n c d T : ℝ} (hb : 0 < b) (hb' : LowerBK g J b)
    (hr : 0 < r) (hrC : r*C ≤ b/12)
    (hx : SlowSpace g f₁ k C (m+n) x) (hy : SlowSpace g f₂ l C (m+n) y)
    (hne : x ≠ y) (hm : IsLocalMin (logCost (penalty g f₁ c (b/12) T r m n)
      (penalty g f₂ d (b/12) T r m n)) (x,y)) :
    k + l < Rk := by
  obtain ⟨U,hU,ha⟩ := hx.levi_le hn hk h₁ hb hr hrC c T
  obtain ⟨W,hW,hd⟩ := hy.levi_le hn hk h₂ hb hr hrC d T
  exact (Nat.add_le_add hU hW).trans_lt (Frankel.sum_lt hk hc hb hb' hne hm
    (penalty_regular hn _ _ _ _ _ _ _) (penalty_regular hn _ _ _ _ _ _ _) U W ha hd)


end AncientKRF.Soliton.Hamiltonian
end
