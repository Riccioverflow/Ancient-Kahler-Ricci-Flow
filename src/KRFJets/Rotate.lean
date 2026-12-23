import KRFJets.Laplacian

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

abbrev turn (h : IsKahler g J) (X : VF I M) : VF I M :=
  ⟨fun p => J p (X p), h.smooth X X.contMDiff⟩

def Rot (J : TangentJ I M) (A C : TF 1) : Prop :=
  ∀ x (v : TangentSpace I x), C x (one v) = -A x (one (J x v))

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem turn_normal (h : IsKahler g J) (x : M) (X : VF I M) (hx : Normal g x X) :
    Normal g x (turn h X) := by
  intro W
  exact (h.parallel X X.contMDiff x (W x)).trans ((congrArg (J x) (hx W)).trans (map_zero _))

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem on_normal (g : SmoothRiemannianMetric I M) {s : ℕ} (A : TF s)
    (x : M) (D : VF I M) (V : Fin s → VF I M) (hn : ∀ i, Normal g x (V i)) :
    d1 g A x (Fin.cons (D x) (fun i => V i x)) =
      mvfderiv (I := I) (fun p => A p (fun i => V i p)) x (D x) := by
  rw [(derivs g A).first.eval_smooth_slots D V x, Finset.sum_eq_zero, sub_zero]
  intro i _
  rw [hn i D]
  exact (A x).map_coord_zero i (by simp)

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem on_normal_one (g : SmoothRiemannianMetric I M) (A : TF 1)
    (x : M) (D Y : VF I M) (hn : Normal g x Y) :
    d1 g A x (vec2 (D x) (Y x)) =
      mvfderiv (I := I) (fun p => A p (one (Y p))) x (D x) := by
  have eq : vec2 (D x) (Y x) = Fin.cons (D x) (one (Y x)) := by
    funext i; fin_cases i <;> rfl
  rw [eq]
  exact on_normal g A x D (fun _ => Y) (fun _ => hn)

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem on_normal_two (g : SmoothRiemannianMetric I M) (A : TF 2)
    (x : M) (D U Y : VF I M) (hu : Normal g x U) (hn : Normal g x Y) :
    d1 g A x (Fin.cons (D x) (Fin.cons (U x) (one (Y x)))) =
      mvfderiv (I := I) (fun p => A p (vec2 (U p) (Y p))) x (D x) := by
  let V : Fin 2 → VF I M := ![U,Y]
  have h (i : Fin 2) : Normal g x (V i) := by fin_cases i; exact hu; exact hn
  have eq : Fin.cons (U x) (one (Y x)) = (fun i => V i x) := by
    funext i; fin_cases i <;> rfl
  have eq' (p : M) : (fun i => V i p) = vec2 (U p) (Y p) := by
    funext i; fin_cases i <;> rfl
  rw [eq,on_normal g A x D V h]
  simp only [eq']

end Harnack.Jets
end AncientKRF
