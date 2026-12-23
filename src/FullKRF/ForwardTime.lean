import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Maximal.Flow

/-! # The positive scalar curvature lifetime estimate in arbitrary dimension

This generalizes the pinned DifferentialGeometry Estimates.FiniteTime.Solution argument.
We keep the dimension as the finrank throughout and use the dimension-independent
scalar evolution comparison from Estimates.FiniteTime.Scalar.
-/
noncomputable section
namespace AncientKRF.Paper.Forward

open DifferentialGeometry DifferentialGeometry.RicciFlow
open _root_.Bundle Set
open Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] in
private theorem initialMin_of_start
    {c0 : Real}
    (g0 : SmoothRiemannianMetric I M)
    (S : Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hstart : S.metric 0 = g0)
    (hmin : InitialScalarMinimum (M := M)
      (fun _t x => metricScalarAt (I := I) (M := M) g0 x) c0) :
    InitialScalarMinimum (M := M) S.scalar c0 := by
  have hstart_base : S.metric 0 = g0 := by
    simpa using hstart
  rcases hmin with ⟨x0, hx0, hlower⟩
  refine ⟨x0, ?_, ?_⟩
  · simpa [Geometry.Metric.SolutionBasic.SolutionFamily.scalar, hstart_base] using hx0
  · intro x
    simpa [Geometry.Metric.SolutionBasic.SolutionFamily.scalar, hstart_base] using hlower x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem scalar_sq_le_ric
    {N : ℕ} (hdim : Module.finrank Real E = N) (hN : 0 < N)
    (S : Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : Real) (x : M) :
    (1 / (N : ℝ) : Real) * (S.scalar t x) ^ 2 ≤ Geometry.Metric.Family.ricciNorm (I := I) S t x := by
  classical
  let : Nonempty (Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E) :=
    ⟨⟨0, by simpa [hdim] using hN⟩⟩
  let basis : Module.Basis
      (Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E) Real
      (TangentSpace I x) :=
    Geometry.Coordinates.coordinateFrameAtToBasis (I := I) x
  let gInv :
      Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E →
        Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E → Real :=
    fun k l =>
      Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChartComponent
        (I := I) (S.metric t) x k l (extChartAt I x x)
  have hinv :
      Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (S.metric t) x
        basis gInv := by
    simpa [basis, gInv] using
      Geometry.Coordinates.MetricCompatibility.inverseMetricFlatModelInChart_metricInverseInBasis_center
        (I := I) (S.metric t) x
  have h :=
    Geometry.Operator.metricTracePair_sq_div_finrank_le_normSq
      (I := I) (g := S.metric t) (basis := basis)
      (gInv := gInv) hinv (S.ricciAt t x)
  have hcard :
      (1 / (Fintype.card
        (Geometry.Coordinates.CoordinateIdx (𝕜 := Real) E) : Real)) =
        (1 / (N : ℝ) : Real) := by
    simp [Geometry.Coordinates.CoordinateIdx, hdim]
  have hcoef : ((Module.finrank Real E : Real)⁻¹) = ((N : ℝ)⁻¹ : Real) := by
    simp [hdim]
  rw [Geometry.Metric.SolutionBasic.SolutionFamily.scalar_apply]
  simpa [Geometry.Metric.SolutionBasic.SolutionFamily.scalar, Geometry.Metric.Family.ricciNorm,
    Geometry.Coordinates.CoordinateIdx, hcard, hcoef] using h

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lifespan_le
    [CompactSpace M] [Nonempty M] [I.Boundaryless]
    (g0 : SmoothRiemannianMetric I M)
    {N : ℕ} (hdim : Module.finrank Real E = N) (hN : 0 < N)
    (hscalar_pos : ∀ x : M,
      0 < metricScalarAt (I := I) (M := M) g0 x)
    {c0 T : Real} (hT : 0 < T)
    (hmin : InitialScalarMinimum (M := M)
      (fun _t x => metricScalarAt (I := I) (M := M) g0 x) c0)
    (S : Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (hstart : S.metric 0 = g0) :
    T ≤ (N : ℝ) / (2 * c0) ∧ ScalarLowerBarrierBoundUpToPole S.scalar N c0 T := by
  classical
  let G := Geometry.Metric.Family.flowG (I := I) S
  let scalarLap : Real → M → Real := fun t x =>
    Geometry.Operator.Family.laplacianAt (I := I) G t (S.scalar t) x
  have hSmooth : IsSmoothSolutionOn (I := I) (M := M) S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) :=
    smoothOfSolution (I := I) S hS
  have hinit_min : InitialScalarMinimum (M := M) S.scalar c0 :=
    initialMin_of_start (I := I) (M := M) g0 S hstart hmin
  have hstart_base : S.metric 0 = g0 := by
    simpa using hstart
  have hinit_pos : ∀ x : M, 0 < S.scalar 0 x := by
    intro x
    simpa [Geometry.Metric.SolutionBasic.SolutionFamily.scalar, hstart_base] using
      hscalar_pos x
  have hc0 : 0 < c0 :=
    InitialScalarMinimum.pos_of_forall_pos (M := M) hinit_min hinit_pos
  have hscalar_cont : ∀ U : Real, 0 ≤ U → U < T →
      ContinuousOn (fun p : Real × M => S.scalar p.1 p.2)
        (Analysis.Parabolic.spacetimeSlab (M := M) U) := by
    intro U _hU hUT
    convert! Geometry.Metric.SolutionBasic.SolutionFamily.scalar_continuousOn (I := I) (M := M) S hSmooth.scalarContinuousOn U
      (fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hUT⟩) using 1
  have hevol : ScalarEvolutionEquationOn
      (D := Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)
      S.scalar scalarLap (Geometry.Metric.Family.ricciNorm (I := I) S) := by
    have hricci : Geometry.Metric.Family.ricciNorm (I := I) S = fun t x =>
        Geometry.Metric.TensorInner.FiberMetric.inner0S (I := I) (S.metric t) x 2
          (S.ricciAt t x) (S.ricciAt t x) := by
      funext t x
      rw [Geometry.Metric.Family.ricciNorm, Geometry.Metric.TensorInner.FiberMetric.normSq0S_eq_inner]
      rfl
    rw [hricci]
    simpa [G, scalarLap] using
      (scalar_evolution_of_smooth_solution (I := I) (M := M) S hSmooth
        (Geometry.Metric.Family.flowG (I := I) S)
        (by intro t; rfl) (by intro t; rfl))
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hKExists : ∀ U : Real, 0 < U → U < T →
      U < scalarBlowupTime N c0 →
      ∃ K : NNReal, ∀ t : Real, t ∈ Set.Icc 0 U →
        LipschitzOnWith K (fun a : Real => scalarLowerReaction N a)
          (Analysis.Parabolic.scalarWeakMaximumPrincipleValueSet (M := M) U
            S.scalar (scalarLowerBarrier N c0)) := by
    intro U hU hUT hPole
    have hden : ∀ t : Real, t ∈ Set.Icc 0 U →
        0 < 1 - (2 / (N : ℝ) : Real) * c0 * t :=
      scalarLowerBarrier_denominator_pos_on_Icc_of_lt_blowup
        (n := N) (c0 := c0) hn hc0 hPole
    have hbar_cont : ContinuousOn (scalarLowerBarrier N c0) (Set.Icc 0 U) := by
      unfold scalarLowerBarrier
      have hden_cont : ContinuousOn (fun t : Real => 1 - (2 / (N : ℝ) : Real) * c0 * t)
          (Set.Icc 0 U) := by
        fun_prop
      exact continuousOn_const.div hden_cont (fun t ht => ne_of_gt (hden t ht))
    have hcompact : IsCompact
        (Analysis.Parabolic.scalarWeakMaximumPrincipleValueSet (M := M) U
          S.scalar (scalarLowerBarrier N c0)) :=
      Analysis.Parabolic.scalarWeakMaximumPrincipleValueSet_isCompact
        (M := M) U S.scalar (scalarLowerBarrier N c0)
        (hscalar_cont U (le_of_lt hU) hUT) hbar_cont
    exact exists_scalarLowerReaction_lipschitzOn_valueSet
      (M := M) (N : ℝ) U S.scalar (scalarLowerBarrier N c0) hcompact
  let K : Real → NNReal := fun U =>
    if h : 0 < U ∧ U < T ∧ U < scalarBlowupTime N c0 then
      Classical.choose (hKExists U h.1 h.2.1 h.2.2)
    else 0
  have hreg : ∀ U : Real, 0 < U → U < T →
      U < scalarBlowupTime N c0 →
      ScalarLowerBoundWeakMaximumPrincipleRegularity (I := I) G U N c0 S.scalar (K U) := by
    intro U hU hUT hPole
    have hsubset : ∀ t : Real, t ∈ Set.Icc 0 U →
        t ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT).carrier := by
      intro t ht
      exact ⟨ht.1, lt_of_le_of_lt ht.2 hUT⟩
    have hden : ∀ t : Real, t ∈ Set.Icc 0 U →
        1 - (2 / (N : ℝ) : Real) * c0 * t ≠ 0 := by
      intro t ht
      exact ne_of_gt (scalarLowerBarrier_denominator_pos_on_Icc_of_lt_blowup
        (n := N) (c0 := c0) hn hc0 hPole t ht)
    exact scalarRegularityOfSmooth (I := I) (M := M) S hSmooth G U N c0 (K U)
      hsubset (by intro t _ht; rfl) hden
  have hlap : ∀ U : Real, 0 < U → U < T →
      U < scalarBlowupTime N c0 →
      ScalarLaplacianRealizesHeatOperatorOn (I := I) G U S.scalar scalarLap := by
    intro U _hU _hUT _hPole
    exact ScalarLaplacianRealizesHeatOperatorOn.of_laplacianAt
      (I := I) (by intro t _ht x; rfl)
  have hricci : ∀ U : Real, 0 < U → U < T →
      U < scalarBlowupTime N c0 →
      ∀ t : Real, t ∈ Set.Icc 0 U → ∀ x : M,
        (1 / (N : ℝ) : Real) * (S.scalar t x) ^ 2 ≤ Geometry.Metric.Family.ricciNorm (I := I) S t x := by
    intro _U _hU _hUT _hPole t _ht x
    exact scalar_sq_le_ric (I := I) (M := M) hdim hN S t x
  have hF_lip : ∀ U : Real, 0 < U → U < T →
      U < scalarBlowupTime N c0 →
      ∀ t : Real, t ∈ Set.Icc 0 U →
        LipschitzOnWith (K U) (fun a : Real => scalarLowerReaction N a)
          (Analysis.Parabolic.scalarWeakMaximumPrincipleValueSet (M := M) U
            S.scalar (scalarLowerBarrier N c0)) := by
    intro U hU hUT hPole t ht
    dsimp [K]
    rw [dite_eq_left ⟨hU, hUT, hPole⟩]
    exact Classical.choose_spec (hKExists U hU hUT hPole) t ht
  refine ⟨?_,scalarLowerBarrierBoundUpToPole_of_scalarEvolution_closedOpen
    (I := I) hT G N c0 hn hc0 S.scalar scalarLap (Geometry.Metric.Family.ricciNorm (I := I) S) K
    hreg hevol hlap hricci (InitialScalarMinimum.lowerBound hinit_min) hF_lip⟩
  exact positive_scalar_finite_time_of_scalarEvolution_closedOpen
    (I := I) hT G N c0 hn S.scalar scalarLap
    (Geometry.Metric.Family.ricciNorm (I := I) S) K hinit_min hinit_pos
    hscalar_cont hreg hevol hlap hricci hF_lip


end AncientKRF.Paper.Forward
end
