import KRFStrong.Identity

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Harnack.Strong
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets DifferentialGeometry.Analysis.Calculus
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family
open CovariantDerivative Realization
open scoped RealInnerProductSpace
open RankMP

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
variable [NeZero (Module.finrank ℝ E)] [IsContMDiffRiemannianBundle I ∞ F V]
  [SigmaCompactSpace M]

/-- A scalar supersolution gives a positive endomorphism system on any
fixed Riemannian vector bundle with a smooth parallel metric. -/
theorem end_heat (h : EternalKappaSolution S J κ) (D : CovariantDerivative I F V)
    (hs : ContMDiffCovariantDerivative D ∞) (hc : D.IsMetricCompatible)
    {f : ℝ → M → ℝ}
    (hf : ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ (fun z : ℝ × M => f z.1 z.2))
    (hn : ∀ t x, 0 ≤ f t x) (hu : ∀ t x, 0 ≤ heat S t x f) :
    PositiveHeat S.metric (fun _ => D)
      (fun t y => f t y • ContinuousLinearMap.id ℝ (V y)) := by
  have hm := h.smooth
  rw [JointSmooth,univ_prod_univ,contMDiffOn_univ] at hm
  refine ⟨hm,fun _ => hs,fun _ => hc,?_,?_,?_⟩
  · intro t x
    exact ContinuousLinearMap.isPositive_id.smul_of_nonneg (hn t x)
  · have hi : ContMDiff I (I.prod 𝓘(ℝ,F →L[ℝ] F)) ∞
        (fun y => TotalSpace.mk' (F →L[ℝ] F)
          (E := fun x : M => V x →L[ℝ] V x) y (ContinuousLinearMap.id ℝ (V y))) :=
      contMDiff_id.clm_bundle_id
    exact hf.smul_bundle (hi.comp contMDiff_snd)
  · intro t x
    refine ⟨heat S t x f • ContinuousLinearMap.id ℝ (V x),?_,?_⟩
    · intro v
      change 0 ≤ ⟪heat S t x f • v, v⟫
      rw [real_inner_smul_left]
      exact mul_nonneg (hu t x) real_inner_self_nonneg
    · have ft : ContMDiff I 𝓘(ℝ,ℝ) ∞ (f t) :=
        hf.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
      have ht := (Minimum.jet S hf t x).eqn.1.smul_const (ContinuousLinearMap.id ℝ (V x))
      rw [scalar_end_lap _ D ft,← add_smul]
      change HasDerivAt _ ((_ + (deriv (fun s => f s x) t -
        laplacian (metricCov (S.metric t)) (S.metric t) (f t) x)) • _) _
      rw [add_sub_cancel]
      exact ht


end Harnack.Strong
end AncientKRF
