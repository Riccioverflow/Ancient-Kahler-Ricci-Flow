import KRFRank.RiseDistance
import KRFRank.UniformLocal
import KRFRank.HeightShort

/-! # Local derivative bounds extend over a neighborhood of a compact critical set -/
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

variable {S : Set M} {d : ℝ} {k : ℕ}

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E fun x : M => TangentSpace 𝓘(ℝ,E) x] in
theorem CriticalSubset.slow_global (h : CriticalSubset g f S d k)
    (hn : IsMetricNorm (I := I₁) (M := M) g) (hc : Controlled g f)
    (hl : ∀ p ∈ S, LocallySlow g f k p) :
    SlowNear g f k S := by
  obtain ⟨U,ho,hU,C,hC,b,hb,hG⟩ := uniform_local h.compact hl
  obtain ⟨r,hr,hr',hd⟩ := h.decay hc
  have ha : 0 < b/2 := by positivity
  obtain ⟨W,hW,hw,he,hd'⟩ := hd (b/2*(1-r)) (mul_pos ha (sub_pos.mpr hr'))
  refine ⟨U ∩ W,ho.inter hW,subset_inter hU hw,C,hC,fun y n hy => ?_⟩
  let p (j : ℕ) := rise g f j y
  have h₀ : p 0 = y := by simp [p]
  have ht : Band.Short p r (b/2) n := by
    refine Band.short_of_height (u := altitude g f d y) hr hr' ha
      (fun j hj => hd' y j (hy j hj.le).2)
      ((neg_le_abs _).trans (he _ (hy 0 (Nat.zero_le _)).2))
      ((le_abs_self _).trans (he _ (hy n le_rfl).2)) (fun i hi => ?_)
    simp only [p,altitude,rise_succ,sub_sub_sub_cancel_right]
    exact rise_distance hn f _
  have hh : p 0 ∈ U := (hy 0 (Nat.zero_le n)).1
  rw [h₀] at hh
  apply hG y hh n
  intro j hj
  have hh' := ht.diameter hr hr' ha.le hj
  rw [h₀,show (2:ℝ) * (b/2) = b by ring] at hh'
  exact hh'


end AncientKRF.Soliton.Hamiltonian
end
