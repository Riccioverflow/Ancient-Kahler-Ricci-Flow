import KRFOrbit.Fixed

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

namespace Orbit
open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.LieDerivative
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open Harnack Harnack.Steady Harnack.Minimum
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
  {p : M} {X : SmoothField I M}
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem rotate (A : E →L[ℝ] E) (e j : E) (a : ℝ) (he : A e = -a • j) (hj : A j = a • e)
    (Z : ℝ → E) (hz : Z 0 = e) (hd : ∀ t, HasDerivAt Z (A (Z t)) t) (t : ℝ) :
    Z t = Real.cos (a*t) • e - Real.sin (a*t) • j := by
  let Y (r : ℝ) := Real.cos (a*r) • e - Real.sin (a*r) • j
  have d (r : ℝ) : HasDerivAt Y (A (Y r)) r := by
    have u := (hasDerivAt_id' r).const_mul a
    have h := (u.cos.smul_const e).sub (u.sin.smul_const j)
    refine h.congr_deriv ?_
    unfold Y
    rw [map_sub,map_smul,map_smul,he,hj,smul_smul,smul_smul]
    module
  have eq : Z = Y := ODE_solution_unique_univ (s := fun _ => Set.univ)
    (v := fun _ => A) (t₀ := 0) (fun _ => A.lipschitzWith.lipschitzOnWith)
    (fun r => ⟨hd r,mem_univ _⟩) (fun r => ⟨d r,mem_univ _⟩)
    (by simp [Y,hz])
  exact congrFun eq t

omit [CompleteSpace E] in
theorem returns (g : SmoothRiemannianMetric I M) (hc : Complete X) (hp : X p = 0)
    (e j : TangentSpace I p) (a : ℝ) (ha : 0 < a)
    (he : leviCivitaConnection g X p e = -a • j) (hj : leviCivitaConnection g X p j = a • e) :
    (mfderiv I I (act hc (2*Real.pi/a)) p e : E) = (e : E) := by
  let A : E →L[ℝ] E := leviCivitaConnection g X p
  let Z (t : ℝ) : E := (mfderiv I I (act hc t) p e : E)
  have z : Z 0 = e := by
    have hi : (act hc 0 : M → M) = id := funext (curveAt_zero _ hc)
    unfold Z
    rw [hi,mfderiv_id]
    rfl
  have h := rotate (E := E) A e j a he hj Z z (linearization g hc hp e) (2*Real.pi/a)
  rw [mul_div_cancel₀ _ ha.ne',Real.cos_two_pi,Real.sin_two_pi] at h
  exact h.trans (show (1:ℝ) • (e:E) - (0:ℝ) • (j:E) = (e:E) by module)

end Orbit
end AncientKRF
