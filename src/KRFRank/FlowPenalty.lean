import KRFRank.CostLevi

/-! # Small Levi forms from a bound on the terminal differential -/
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


def penalty (g : SmoothRiemannianMetric I₁ M) (f : SF) (d ε T r m n : ℝ) (x : M) :=
  (-ε) * cost g f d 0 T x + r * cost g f d m (m+n) x

def SlowSpace (g : SmoothRiemannianMetric I₁ M) (f : SF) (k : ℕ) (C t : ℝ) (x : M) : Prop :=
  ∃ U : Submodule ℝ (V x), k ≤ Module.finrank ℝ U ∧
    ∀ v ∈ U, expansion g f x v t ≤ C * g.inner x v v

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle fun x : M => TangentSpace 𝓘(ℝ,E) x] [IsRiemannianManifold 𝓘(ℝ,E) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E fun x : M => TangentSpace 𝓘(ℝ,E) x] in
theorem expansion_nonneg (g : SmoothRiemannianMetric I₁ M) (f : SF)
    (x : M) (v : V x) (t : ℝ) : 0 ≤ expansion g f x v t := by
  unfold expansion
  by_cases h : mfderiv I₁ I₁ (rise g f t) x v = 0
  · simp [h]
  exact (g.pos _ _ h).le

theorem penalty_regular (hn : IsMetricNorm (I := I₁) (M := M) g)
    (f : SF) (d ε T r m n : ℝ) : Regular hn (penalty g f d ε T r m n) :=
  (cost_regular hn f d 0 T).linear (cost_regular hn f d m (m+n)) (-ε) r

theorem penalty_levi (hn : IsMetricNorm (I := I₁) (M := M) g)
    (hk : IsKahler g J) (hs : HolField g J (gradG g f)) (d ε T r m n : ℝ)
    (x : M) (v : V x) :
    levi hn J (penalty g f d ε T r m n) x v =
      (-ε) * (expansion g f x v T - g.inner x v v) +
        r * (expansion g f x v (m+n) - expansion g f x v m) := by
  unfold penalty
  rw [levi_linear (cost_regular hn _ _ _ _) (cost_regular hn _ _ _ _),
    cost_levi hn hk hs,cost_levi hn hk hs,expansion_zero]

theorem SlowSpace.levi_le (hn : IsMetricNorm (I := I₁) (M := M) g)
    (hk : IsKahler g J) (hs : HolField g J (gradG g f))
    {k : ℕ} {C b r m n : ℝ} (hb : 0 < b) (hr : 0 < r) (hrC : r*C ≤ b/12)
    (h : SlowSpace g f k C (m+n) x) (d T : ℝ) :
    ∃ U : Submodule ℝ (V x), k ≤ Module.finrank ℝ U ∧
      ∀ v ∈ U, levi hn J (penalty g f d (b/12) T r m n) x v ≤ b/6 * g.inner x v v := by
  obtain ⟨U,hk',hu⟩ := h
  refine ⟨U,hk',fun v hv => ?_⟩
  rw [penalty_levi hn hk hs]
  have h₀ := expansion_nonneg g f x v 0
  rw [expansion_zero] at h₀
  linarith only [mul_nonneg hb.le (expansion_nonneg g f x v T),
    mul_nonneg hr.le (expansion_nonneg g f x v m),
    mul_le_mul_of_nonneg_left (hu v hv) hr.le,mul_le_mul_of_nonneg_right hrC h₀]


end AncientKRF.Soliton.Hamiltonian
end
