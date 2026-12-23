import KRFJets.Energy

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

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem gradient_length (S : SolutionFamily (I := I) (M := M))
    (t : ℝ) (x : M) (A : ℝ → TF 1) (hn : d1 (S.metric t) (A t) x = 0) :
    gradientFun (S.metric t) (lengthSq S A t) x = 0 := by
  apply gradientFun_eq_zero_of_mfderiv_eq_zero
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨V,hV⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x v
  subst v
  let g := S.metric t
  have hz : nabla0SFun 1 (metricCov g) V (A t) x = 0 := by
    apply tensor0SSpace_ext
    intro y
    rw [← (derivs g (A t)).first.apply]
    change d1 (S.metric t) (A t) x _ = _
    rw [hn,Tensor0SSpace.zero_apply,Tensor0SSpace.zero_apply]
  have h := inner0S_nabla (metricCov g) g (leviCivitaConnection_isMetricCompatible g)
    (A t) (A t) V x
  rw [hz] at h
  simp only [inner0S,Metric.MetricFiberData.inner,map_zero,add_zero] at h
  exact h

end Harnack.Jets
end AncientKRF
