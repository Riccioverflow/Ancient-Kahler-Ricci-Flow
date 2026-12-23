import KRFPropagation.Evolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Regularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Equation.Norm

/-! # Scalar jets for the square of scalar curvature and the squared Ricci norm -/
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

namespace TwoPlanes
open Harnack Harnack.Height Harnack.Jets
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
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 2000000

set_option backward.isDefEq.respectTransparency false

variable [SigmaCompactSpace M] {F : AncientFlow I M}

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] [SigmaCompactSpace M] in
theorem jet_square (hf : ScalarJet S t x f r) :
    ScalarJet S t x (fun s y => (f s y)^2)
      (2 * f t x * r - 2 * (S.metric t).inner x
        (gradientFun (S.metric t) (f t) x) (gradientFun (S.metric t) (f t) x)) := by
  simp only [sq]
  have h := hf.eqn.1.mul hf.eqn.1
  refine ⟨hf.reg.mul hf.reg,h.differentiableAt.hasDerivAt,?_⟩
  rw [← hf.eqn.2]
  have hl := laplacian_mul_at (metricCov (S.metric t)) _ hf.reg.first hf.reg.first
    hf.reg.grad hf.reg.grad
  have eq : Family.laplacianAt (flowG S) t (fun y => f t y * f t y) x =
      f t x * Family.laplacianAt (flowG S) t (f t) x +
      f t x * Family.laplacianAt (flowG S) t (f t) x +
      2 * (S.metric t).inner x (gradientFun (S.metric t) (f t) x)
        (gradientFun (S.metric t) (f t) x) := hl
  unfold heat
  erw [eq,h.deriv]
  ring

theorem scalar_jet (h : F.KappaSolution J κ) (ht : t < 0) (x : M) :
    ScalarJet F.S t x F.S.scalar (2 * ricciNorm F.S t x) := by
  have hh := (Propagation.scalar_heat h ht x).1
  have hd := (scalar_curvature_evolution F.S F.onPast ⟨t,ht⟩ x).hasDerivAt (Iic_mem_nhds ht)
  refine ⟨hh.reg,hh.eqn.1,?_⟩
  unfold heat
  rw [hd.deriv,add_sub_cancel_left]
  rfl

omit [BoundarylessManifold I M] in
theorem ricci_jet (F : AncientFlow I M) (ht : t < 0) (x : M) :
    ScalarJet F.S t x (ricciNorm F.S) (-2 * ricciGradSq F.S t x + 4 * ricciReact F.S t x) := by
  have hs := smoothOfSolution F.S F.onPast
  have hd := (ricciHeatSmooth F.S hs ⟨t,ht⟩ x).hasDerivAt (Iic_mem_nhds ht)
  refine ⟨⟨Eventually.of_forall (hs.ricciRegular.ricci_norm_space t ht.le),
    hs.ricciRegular.ricci_norm_grad t ht.le x⟩,hd.differentiableAt.hasDerivAt,?_⟩
  unfold heat
  rw [hd.deriv]
  exact add_sub_cancel_left _ _

end TwoPlanes
end AncientKRF
end
