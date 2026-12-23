import KRFHarnack.Contact
import KRFSplitting.Evolution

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

variable {s : ℕ}

abbrev derivs (g : SmoothRiemannianMetric I M) (A : TF s) :=
  CanonicalSpatialDerivs0S.ofSmoothConnection (metricCov g) (metricCov_smooth g) A

abbrev d1 (g : SmoothRiemannianMetric I M) (A : TF s) := (derivs g A).nablaA
abbrev d2 (g : SmoothRiemannianMetric I M) (A : TF s) := (derivs g A).nabla2A
abbrev lap (g : SmoothRiemannianMetric I M) (A : TF s) (x : M) :=
  roughLap0STensor g (d2 g A x)

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem unique {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {A : TF s} {B C : TF (s+1)} (h : TotalNabla0SRealizes s cov A B)
    (k : TotalNabla0SRealizes s cov A C) : B = C := by
  apply ContMDiffSection.ext
  intro x
  apply tensor0SSpace_ext
  intro v
  obtain ⟨X,hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x (v 0)
  have eq : v = Fin.cons (X x) (fun i => v i.succ) := by
    funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [hX]
  rw [eq,h.apply,k.apply]

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem d1_eq (g : SmoothRiemannianMetric I M) (A : TF s) (x : M) :
    d1 g A x = totalNabla0SFun s (metricCov g) A x := by
  apply tensor0SSpace_ext
  intro v
  obtain ⟨X,hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x (v 0)
  have eq : v = Fin.cons (X x) (fun i => v i.succ) := by
    funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [hX]
  rw [eq,totalNabla0SFun_apply_section]
  exact (derivs g A).first.apply _ _ _

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem d2_eq (g : SmoothRiemannianMetric I M) (A : TF s) :
    d2 g A = d1 g (d1 g A) :=
  unique (derivs g A).second (derivs g (d1 g A)).first

end Harnack.Jets
end AncientKRF
