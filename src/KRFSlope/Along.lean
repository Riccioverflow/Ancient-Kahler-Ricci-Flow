import KRFSlope.Shi
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.TensorDerivativeAlong

/-! # A uniform first derivative estimate at the moving centers. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.TimeInterval
open FiberMetric Curvature.Bounds

namespace AncientKRF
namespace Slope
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}
  {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}

local notation "N" => Module.finrank ℝ E

open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "vel" => fun (γ : ℝ → M) (s : ℝ) => mfderiv 𝓘(ℝ,ℝ) I γ s 1

omit [NeZero N] [SigmaCompactSpace M] in
theorem ric_deriv {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ) (hg : IsGeodesic g γ)
    (t : ℝ) :
    HasDerivAt (fun s => ricciTensor g (γ s) (vel γ s) (vel γ s))
      (ricCovTower g g 1 (γ t) (fun _ => vel γ t)) t := by
  let V := vel γ
  have h2 : ContMDiffAt 𝓘(ℝ,ℝ) I 2 γ t := hγ.contMDiffAt.of_le (by decide)
  have hV : CovariantDerivativeAlong.covDerivAlong g γ V t = 0 :=
    covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two g γ t h2 (hg t)
  have d := tensor_eval_deriv g (metricRicci g) γ (fun _ => V) t
    (hγ.contMDiffAt.mdifferentiableAt (by simp)) (fun _ => differentiableAt_chartRepAt_curveVelocity h2)
  have z (a : Fin 2) : metricRicci g (γ t) (Function.update (fun _ : Fin 2 => V t) a
      (CovariantDerivativeAlong.covDerivAlong g γ V t)) = 0 :=
    (metricRicci g (γ t)).map_coord_zero a (by rw [Function.update_self,hV])
  simp only [z, Finset.sum_const_zero, add_zero] at d
  have eq (s : ℝ) : metricRicci g (γ s) (fun _ => V s) = ricciTensor g (γ s) (V s) (V s) := by
    rw [← metricRicciAt_apply_eq_ricciTensor]
    simp only [metricRicci, Curvature.CovariantDerivative.ricciSection_apply, metricRicciAt]
    congr 1
    funext i
    fin_cases i <;> rfl
  have f : Fin.cons (V t) (fun _ : Fin 2 => V t) = (fun _ : Fin 3 => V t) := by
    funext i
    cases i using Fin.cases <;> rfl
  simp only [eq] at d
  change HasDerivAt _ (ricCovTower g g 1 (γ t) (fun _ => V t)) t
  rw [← f]
  exact d

omit [SigmaCompactSpace M] in
theorem ric_speed {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ) (hg : IsGeodesic g γ)
    (hu : ∀ t, g.inner (γ t) (vel γ t) (vel γ t) = 1)
    {C : ℝ} (hC : ∀ x, Real.sqrt (normSq0S g x 3 (ricCovTower g g 1 x)) ≤ C)
    (t : ℝ) :
    ∃ a : ℝ, HasDerivAt (fun s => ricciTensor g (γ s) (vel γ s) (vel γ s)) a t ∧ |a| ≤ C := by
  refine ⟨_,ric_deriv hγ hg t,?_⟩
  let e := smoothOrthoFrameBasis g (γ t)
  have he (i j : Fin N) : g.inner (γ t) (e i) (e j) = if i = j then 1 else 0 := by
    simp only [e,smoothOrthoFrameBasis_apply]
    exact smoothOrthoFrame_orthonormal_at_center g (γ t) i j
  have q := abs_apply_le_sqrt_normSq0S g (γ t) 3 e he
    (ricCovTower g g 1 (γ t)) (fun _ => vel γ t)
  simp only [hu,Real.sqrt_one,Finset.prod_const_one,mul_one] at q
  exact q.trans (hC _)

end Slope
end AncientKRF
