import KRFJets.Dual
import KRFJets.Commute
import KRFJets.MovingWedge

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

def pencil (t : ℝ) (A B : TF 1) (r : ℝ) : TF 1 := A + (r-t) • B

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem pencil_center (t : ℝ) (A B : TF 1) : pencil t A B t = A := by
  rw [pencil,sub_self,zero_smul,add_zero]

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem pencil_rot (t : ℝ) {A B C D : TF 1} (h : Rot J A C) (h' : Rot J B D) (r : ℝ) :
    Rot J (pencil t A B r) (pencil t C D r) := by
  intro x y
  change C x (one y) + (r-t) * D x (one y) =
    -(A x (one (J x y)) + (r-t) * B x (one (J x y)))
  rw [h,h']
  ring

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem prescribe (g : SmoothRiemannianMetric I M) (A : TF 1) (x : M) (t c : ℝ) :
    ∃ V : VF I M, Moves g (pencil t A (dual g V)) x t c := by
  obtain ⟨V,hV⟩ := realize g x (speed g A x c)
  refine ⟨V,fun v => ?_⟩
  rw [pencil_center,← hV]
  change HasDerivAt (fun r => A x v + (r-t) * dual g V x v) (dual g V x v) t
  simpa using (((hasDerivAt_id' t).sub_const t).mul_const (dual g V x v)).const_add (A x v)

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem normal_form (g : SmoothRiemannianMetric I M) (x : M) (w : TangentSpace I x) :
    ∃ V : VF I M, V x = w ∧ d1 g (dual g V) x = 0 := by
  obtain ⟨V,hv,hd⟩ := exists_cov_zero_at (metricCov g) x w
  refine ⟨V,hv,zero_of_one ?_⟩
  intro y z
  rw [dual_d,hd,zero_apply,map_zero,zero_apply]

def Bend (g : SmoothRiemannianMetric I M) (x : M) (τ : ℝ) (B : TF 1) : Prop :=
  ∀ y z, d1 g B x (vec2 y z) = -metricRicci g x (vec2 y z) - 1/(2*τ) * g.inner x y z

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem bent_form (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) (τ : ℝ) :
    ∃ V : VF I M, V x = v ∧ Bend g x τ (dual g V) := by
  let L := (ricciEndAt g (metricRicciAt g x)).toContinuousLinearMap
  obtain ⟨V,hv,hd⟩ := exists_cov_eq_at (metricCov g) x v
    (-L - (1/(2*τ)) • ContinuousLinearMap.id ℝ _)
  refine ⟨V,hv,fun y z => ?_⟩
  rw [dual_d,hd,sub_apply,neg_apply,
    smul_apply,ContinuousLinearMap.id_apply,map_sub,map_neg,map_smul]
  change -g.inner x (ricciEndAt g (metricRicciAt g x) y) z -
    1/(2*τ) * g.inner x y z = _
  rw [ricciEnd_inner,metricRicci_apply]

end Harnack.Jets
end AncientKRF
