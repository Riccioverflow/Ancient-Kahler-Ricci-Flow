import KRFJets.Realization
import KRFJets.Norm
import KRFControl.Reaction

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

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem length_eq (S : SolutionFamily (I := I) (M := M)) (A : ℝ → TF 1)
    (t : ℝ) (x : M) :
    lengthSq S A t x =
      (S.metric t).inner x (up (S.metric t) (A t) x) (up (S.metric t) (A t) x) := by
  rfl

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem norm_basis (g : SmoothRiemannianMetric I M) (x : M) {n : ℕ}
    (e : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (A : Tensor0SSpace 1 I x) :
    inner0S g x 1 A A = ∑ i, (A (one (e i)))^2 := by
  let v := cotangentSharpLinear g x A
  have hv (i) : A (one (e i)) = g.inner x v (e i) := by
    rw [show v = cotangentSharpLinear g x A from rfl, cotangentSharpLinear_apply,
      cotangentSharp_inner_eval]
  change g.inner x v v = _
  have f := frame_represents g x e he v
  have b := congrArg (g.inner x v) f
  rw [← b,map_sum]
  simp only [map_smul,smul_eq_mul,hv,sq]

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem energy_flat (g : SmoothRiemannianMetric I M) (A : TF 1) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (ha : d1 g A x = 0) :
    energy g A x e = 0 := by
  simp [energy,ha,inner0S,Metric.MetricFiberData.inner]

omit [I.Boundaryless] in
theorem Bend.energy_eq (g : SmoothRiemannianMetric I M) (x : M)
    (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    {τ : ℝ} {B : TF 1} (hb : Bend g x τ B) :
    energy g B x e = jetEnergy g x e τ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_basis g x e he]
  refine Finset.sum_congr rfl fun j _ => ?_
  have eq : Fin.cons (e i) (one (e j)) = vec2 (e i) (e j) := by
    funext a; fin_cases a <;> rfl
  rw [tensor0S_curry_apply_cons,eq,hb,metricRicci_apply,metricRicciAt_apply_eq_ricciTensor]
  ring

end Harnack.Jets
end AncientKRF
