import KRFJets.Regular
import KRFJets.FlatGrad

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

open DifferentialGeometry.Geometry.Metric.Family

structure ScalarJet (S : SolutionFamily (I := I) (M := M)) (t : ℝ) (x : M)
    (f : ℝ → M → ℝ) (c : ℝ) : Prop where
  reg : Regular (S.metric t) x (f t)
  eqn : Evolves S t x f c

variable {t a b : ℝ} {x : M} {f k : ℝ → M → ℝ}

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem ScalarJet.add (hf : ScalarJet S t x f a) (hk : ScalarJet S t x k b) :
    ScalarJet S t x (fun r y => f r y + k r y) (a+b) := by
  have h := hf.eqn.1.add hk.eqn.1
  refine ⟨hf.reg.add hk.reg,h.differentiableAt.hasDerivAt,?_⟩
  rw [← hf.eqn.2,← hk.eqn.2]
  have hl := laplacian_add_at (metricCov (S.metric t)) _ hf.reg.first hk.reg.first
    hf.reg.grad hk.reg.grad
  unfold heat Family.laplacianAt
  change _ - laplacian (metricCov (S.metric t)) (S.metric t) (fun y => f t y + k t y) x =
    _ - laplacian (metricCov (S.metric t)) (S.metric t) (f t) x +
    (_ - laplacian (metricCov (S.metric t)) (S.metric t) (k t) x)
  erw [hl,h.deriv]
  ring

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem ScalarJet.mul (hf : ScalarJet S t x f a) (hk : ScalarJet S t x k b)
    (hz : gradientFun (S.metric t) (k t) x = 0) :
    ScalarJet S t x (fun r y => f r y * k r y) (a * k t x + f t x * b) := by
  have h := hf.eqn.1.mul hk.eqn.1
  refine ⟨hf.reg.mul hk.reg,h.differentiableAt.hasDerivAt,?_⟩
  rw [← hf.eqn.2,← hk.eqn.2]
  have hl := laplacian_mul_at (metricCov (S.metric t)) _ hf.reg.first hk.reg.first
    hf.reg.grad hk.reg.grad
  rw [hz,map_zero,mul_zero,add_zero] at hl
  have eq : Family.laplacianAt (flowG S) t (fun y => f t y * k t y) x =
      f t x * Family.laplacianAt (flowG S) t (k t) x +
      k t x * Family.laplacianAt (flowG S) t (f t) x := hl
  unfold heat
  erw [eq,h.deriv]
  ring

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem ScalarJet.weight (hf : ScalarJet S t x f a) (l : ℝ → ℝ) (hl : HasDerivAt l b t) :
    ScalarJet S t x (fun r y => l r * f r y) (b * f t x + l t * a) := by
  have hc : ScalarJet S t x (fun r _ => l r) b := by
    refine ⟨regular_of_smooth _ _ contMDiff_const,hl.differentiableAt.hasDerivAt,?_⟩
    change deriv l t - laplacian (metricCov (S.metric t)) (S.metric t) (fun _ => l t) x = b
    rw [hl.deriv,laplacian_const,sub_zero]
  have h := hf.mul hc (gradientFun_const _ _ _)
  rw [show (fun r y => l r * f r y) = (fun r y => f r y * l r) by
    funext r y; exact mul_comm _ _, show b * f t x + l t * a = a * l t + f t x * b by ring]
  exact h

end Harnack.Jets
end AncientKRF
