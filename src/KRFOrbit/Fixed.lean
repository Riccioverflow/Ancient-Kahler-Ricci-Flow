import KRFSteady.End
import DifferentialGeometry.Geometry.Connection.FlowJacobian
import DifferentialGeometry.Geometry.Exponential.IsometryEquivariance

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
omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem diff (Z : ℝ → TangentSpace I p)
    (h : ContMDiff 𝓘(ℝ,ℝ) I.tangent 2
      (fun s : ℝ => (⟨p, Z s⟩ : TangentBundle I M))) (t : ℝ) :
    DifferentiableAt ℝ (fun s => (Z s : E)) t := by
  let e := trivializationAt E (TangentSpace I) p
  have he : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let L := e.continuousLinearEquivAt ℝ p he
  have hL : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 2 (fun s => L (Z s)) t :=
    (Bundle.contMDiffAt_totalSpace_iff.mp (h t)).2
  have d := (contMDiffAt_iff_contDiffAt.mp hL).differentiableAt (by norm_num)
  have q := L.symm.differentiableAt.comp t d
  simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using q

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem fixed_deriv (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} (hγ : γ = fun _ => p) (Z : ∀ t, TangentSpace I (γ t))
    (h : ContMDiff 𝓘(ℝ,ℝ) I.tangent 2
      (fun s : ℝ => (⟨γ s, Z s⟩ : TangentBundle I M))) (t : ℝ) :
    HasDerivAt (fun s => (Z s : E)) (covDerivAlong g γ Z t : E) t := by
  subst γ
  have d := diff Z h t
  rw [covDerivAlong_const g p Z t d]
  exact d.hasDerivAt

def Complete (X : SmoothField I M) : Prop :=
  ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (fun y => X y)

def act (hc : Complete X) (t : ℝ) : M ≃ₘ⟮I,I⟯ M :=
  curveAtDiffeomorph X X.contMDiff hc t

omit [CompleteSpace E] in
theorem fixed (hc : Complete X) (hp : X p = 0) (t : ℝ) : act hc t p = p :=
  curveAt_eq_self_of_eq_zero X (X.contMDiff.of_le (by simp)) hc hp t

omit [CompleteSpace E] in
theorem linearization (g : SmoothRiemannianMetric I M) (hc : Complete X)
    (hp : X p = 0) (e : TangentSpace I p) (t : ℝ) :
    HasDerivAt (fun s => (mfderiv I I (act hc s) p e : E))
      (leviCivitaConnection g X p (mfderiv I I (act hc t) p e : E) : E) t := by
  let γ (s : ℝ) := curveAt (fun y => X y) hc p s
  let Z : ∀ s, TangentSpace I (γ s) := fun s => mfderiv I I (act hc s) p e
  have hZ : ContMDiff 𝓘(ℝ,ℝ) I.tangent 2
      (fun s : ℝ => (⟨γ s,Z s⟩ : TangentBundle I M)) := by
    have h := contMDiff_curveAt (I := I) (fun y => X y) X.contMDiff hc
    exact ContMDiff.tangentMap_const_apply h
      (f := fun s y => curveAt (fun z => X z) hc y s) p e (by simp)
  have d := fixed_deriv g (show γ = fun _ => p by funext s; exact fixed hc hp s) Z hZ t
  have eq (z : E) : (leviCivitaConnection g X (γ t) z : E) =
      (leviCivitaConnection g X p z : E) :=
    congrArg (fun x : M => (leviCivitaConnection g X x z : E)) (fixed hc hp t)
  refine d.congr_deriv ?_
  exact (covDerivAlong_mfderiv_curveAt_leviCivita g X hc p e t).trans (eq _)

end Orbit
end AncientKRF
