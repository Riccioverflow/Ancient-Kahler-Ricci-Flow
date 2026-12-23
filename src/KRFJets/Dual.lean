import KRFJets.Rotate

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

namespace Harnack.Jets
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

open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent

def dual (g : SmoothRiemannianMetric I M) (V : VF I M) : TF 1 :=
  Bochner.Tensor.Norm.partialEval0SField (MetricCompatibility.Tensor.metricTensorField g) V

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem dual_one (g : SmoothRiemannianMetric I M) (V : VF I M) (x : M)
    (y : TangentSpace I x) :
    dual g V x (one y) = g.inner x (V x) y := by
  rw [dual,Bochner.Tensor.Norm.partialEval0SField_apply,tensor0S_curry_apply_cons,
    MetricCompatibility.Tensor.metricTensorField_apply]
  rfl

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem dual_turn (h : IsKahler g J) (V : VF I M) :
    Rot J (dual g V) (dual g (turn h V)) := by
  intro x y
  rw [dual_one,dual_one]
  exact kahler_skew h x _ _

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem dual_d (g : SmoothRiemannianMetric I M) (V : VF I M) (x : M)
    (u y : TangentSpace I x) :
    d1 g (dual g V) x (vec2 u y) =
      g.inner x (metricCov g (fun p => V p) x u) y := by
  obtain ⟨D,hd,_⟩ := exists_cov_zero_at_apply (metricCov g) x u
  obtain ⟨Y,hy,hY⟩ := exists_cov_zero_at_apply (metricCov g) x y
  subst u y
  rw [on_normal_one g _ x D Y hY]
  simp only [dual_one]
  have e := leviCivitaConnection_isMetricCompatible g (Y := V) (Z := Y)
    (V.contMDiff.mdifferentiableAt (by simp)) (Y.contMDiff.mdifferentiableAt (by simp))
    (Set.mem_univ x) (D x)
  refine e.trans ?_
  change _ + g.inner x (V x) (metricCov g (fun p => Y p) x (D x)) = _
  rw [hY D, map_zero, add_zero]
  rfl

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem realize (g : SmoothRiemannianMetric I M) (x : M) (A : Tensor0SSpace 1 I x) :
    ∃ V : VF I M, dual g V x = A := by
  obtain ⟨V,hV⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x (cotangentSharpLinear g x A)
  refine ⟨V,tensor0SSpace_ext 1 x ?_⟩
  intro v
  have e : v = one (v 0) := by funext i; fin_cases i; rfl
  rw [e,dual_one,hV,cotangentSharpLinear_apply,cotangentSharp_inner_eval]

end Harnack.Jets
end AncientKRF
