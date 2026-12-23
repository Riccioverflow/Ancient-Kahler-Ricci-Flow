import KRFRank.SlowNear

/-! # A compact index obstruction forces a loss of uniform tangent control -/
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

theorem Overlap.slow_failure (h : Overlap g J f) (hn : IsMetricNorm (I := I₁) (M := M) g)
    (hc : RiemannianMetricComplete g) :
    ∃ (F : SF) (S : Set M) (d : ℝ) (k : ℕ),
      HolField g J (gradG g F) ∧ Controlled g F ∧
      CriticalSubset g F S d k ∧ ¬ SlowNear g F k S := by
  obtain ⟨S,T,c,d,k,l,hs,ht,hd,hcd,hkl⟩ := h.pair
  have ha := h.controlled.sign (σ := 1) (by simp)
  have hb := h.controlled.sign (σ := -1) (by simp)
  have hu := hol_signed h.hol 1
  have hv := hol_signed h.hol (-1)
  by_cases h₁ : SlowNear g (signed 1 f) k S
  case neg => exact ⟨_,_,_,_,hu,ha,hs,h₁⟩
  by_cases h₂ : SlowNear g (signed (-1) f) l T
  case neg => exact ⟨_,_,_,_,hv,hb,ht,h₂⟩
  obtain ⟨U,hU,hU'⟩ := h₁.window hs ha
  obtain ⟨W,hW,hW'⟩ := h₂.window ht hb
  have he : Disjoint U.safe W.safe := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' : 1 * f x - c ≤ 0 := U.safe_height hx
    have hy' : -1 * f x - d ≤ 0 := W.safe_height hy
    apply Set.disjoint_left.mp hd (hU _ hx ?_) (hW _ hy ?_)
    · change 1 * f x - c = 0
      linarith only [hx',hy',hcd]
    change -1 * f x - d = 0
    linarith only [hx',hy',hcd]
  obtain ⟨b,hb,hbk⟩ := lower_bisection h.kahler h.positive
  obtain ⟨m,hm⟩ := select_cost U W he (ε := b/12) (by positivity)
  obtain ⟨C,hC,hx⟩ := hU' m
  obtain ⟨D,_,hy⟩ := hW' m
  obtain ⟨r,hr,hc',n,x,y,hne,htx,hty,hl⟩ := hm (max C D) (lt_max_of_lt_left hC)
  exact False.elim (Nat.not_lt_of_le hkl (slow_sum_lt hn h.kahler hc hu hv hb hbk hr hc'
    ((hx x n htx).mono (le_max_left _ _)) ((hy y n hty).mono (le_max_right _ _)) hne hl))


end AncientKRF.Soliton.Hamiltonian
end
