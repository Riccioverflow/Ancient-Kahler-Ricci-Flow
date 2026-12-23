import KRFStrong.EndHeat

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
  [SigmaCompactSpace M] [ConnectedSpace M]

theorem zero_using_bundle [∀ x, FiniteDimensional ℝ (V x)] (h : EternalKappaSolution S J κ) (D : CovariantDerivative I F V)
    (hs : ContMDiffCovariantDerivative D ∞) (hc : D.IsMetricCompatible)
    {f : ℝ → M → ℝ}
    (hf : ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ (fun z : ℝ × M => f z.1 z.2))
    (hn : ∀ t x, 0 ≤ f t x) (hu : ∀ t x, 0 ≤ heat S t x f)
    {s t : ℝ} (hst : s ≤ t) (x y : M) (hz : f t y = 0) (v : V x) (hv : v ≠ 0) :
    f s x = 0 := by
  have q := (end_heat h D hs hc hf hn hu).rank_le hst x y
  rw [hz,zero_smul] at q
  have z : Module.finrank ℝ ((0 : V y →L[ℝ] V y).range) = 0 :=
    Submodule.finrank_eq_zero.mpr (LinearMap.range_eq_bot.mpr rfl)
  rw [z] at q
  have zr := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero q)
  have zero := LinearMap.range_eq_bot.mp zr
  have e : f s x • v = 0 := DFunLike.congr_fun zero v
  exact (smul_eq_zero.mp e).resolve_right hv


end Harnack.Strong
end AncientKRF
