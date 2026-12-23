import KRFDescent.Section

/-! # Covariant derivative of a projected field. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.VectorField

namespace AncientKRF.Descent
open Product
set_option maxHeartbeats 900000
local notation "R" => 𝓘(ℝ,ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
theorem metric_deriv (g : SmoothRiemannianMetric I M) (Z V : SmoothField I M)
    (x : M) (v : TangentSpace I x) :
    mfderiv I R (fun y => g.inner y (Z y) (V y)) x v =
      g.inner x (leviCivitaConnection g Z x v) (V x) +
      g.inner x (Z x) (leviCivitaConnection g V x v) :=
  leviCivitaConnection_isMetricCompatible g (Y := Z) (Z := V)
    (Z.contMDiff.mdifferentiableAt (by simp)) (V.contMDiff.mdifferentiableAt (by simp))
    (mem_univ x) v

/-- The ambient field need not preserve the slice or be parallel. -/
theorem slice_cov (g : SmoothRiemannianMetric I M) (Z : SmoothField (I.prod R) (M × ℝ))
    (x : M) (s : ℝ) (v : TangentSpace I x) :
    leviCivitaConnection g (slice Z s) x v =
      (leviCivitaConnection (g.prod (euclideanMetric (E := ℝ))) Z (x,s) (v,0)).1 := by
  apply LeviCivita.Koszul.eq_of_inner_eq g (x := x)
  intro w
  obtain ⟨V,e⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x w
  let b := g.prod (euclideanMetric (E := ℝ))
  let f := fun p : M × ℝ => b.inner p (Z p) (horizontal V p)
  have eq : (fun y => f (y,s)) = (fun y => g.inner y (slice Z s y) (V y)) :=
    funext fun y => horizontal_pair g y s (Z (y,s)) (V y)
  have h := restriction_deriv s x v (f := f)
    ((Metric.contMDiff_metric_inner b Z (horizontal V)).mdifferentiableAt (by simp))
  have r := (congrArg (fun F : M → ℝ => (mfderiv I R F x v : ℝ)) eq).symm.trans h
  have h := (metric_deriv g (slice Z s) V x v).symm.trans
    (r.trans (metric_deriv b Z (horizontal V) (x,s) (v,0)))
  unfold b at h
  rw [horizontal_cov g V x s v] at h
  let D := leviCivitaConnection (g.prod (euclideanMetric (E := ℝ))) Z (x,s) (v,0)
  erw [horizontal_pair g x s D (V x),
    horizontal_pair g x s (Z (x,s)) (leviCivitaConnection g V x v)] at h
  rw [← e]
  exact add_right_cancel h

end AncientKRF.Descent
