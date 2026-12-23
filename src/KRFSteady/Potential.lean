import KRFSteady.Identity
import DifferentialGeometry.Geometry.Connection.GlobalParallelLineSplitting
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Defs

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

namespace Harnack.Steady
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
open Set Filter Jets DifferentialGeometry.Analysis.Calculus
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family
open CovariantDerivative Realization
open scoped RealInnerProductSpace
open RankMP
open Minimum Ancient Strong
open DifferentialGeometry.DifferentialForm Metric

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem flat_deriv (g : SmoothRiemannianMetric I M) (X : VF I M)
    (x : M) (u v : TangentSpace I x) :
    (cotangentCov (leviCivitaConnection g)).toFun (metricFlat g X) x u v =
      g.inner x (metricCov g (fun y => X y) x u) v := by
  have hf : MDiffAtCotangent (metricFlat g X) x := by
    have h : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun y : M => TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun z : M => TangentSpace I z →L[ℝ] ℝ) y (metricFlat g X y)) :=
      ContMDiff.clm_bundle_apply (b := id) g.contMDiff X.contMDiff
    exact h.contMDiffAt.mdifferentiableAt (by simp)
  obtain ⟨Y,hy,_⟩ := exists_cov_zero_at_apply (metricCov g) x v
  subst v
  have d := cotangentCov_dualPairing (leviCivitaConnection g) hf
    (Y.contMDiff.mdifferentiableAt (by simp)) u
  have e := leviCivitaConnection_isMetricCompatible g (Y := X) (Z := Y)
    (X.contMDiff.mdifferentiableAt (by simp)) (Y.contMDiff.mdifferentiableAt (by simp))
    (Set.mem_univ x) u
  exact add_right_cancel (d.symm.trans e)

omit [CompleteSpace E] in
theorem primitive [SimplyConnectedSpace M] (g : SmoothRiemannianMetric I M) (X : VF I M)
    (hx : ∀ x u, metricCov g (fun y => X y) x u = -ricciSharp g x u) :
    ∃ f : C^∞⟮I, M; ℝ⟯, ∀ x, ∀ v : TangentSpace I x,
      mvfderiv (I := I) f x v = g.inner x (X x) v := by
  let θ := metricFlat g X
  have hf : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M => TangentSpace I y →L[ℝ] ℝ) x (θ x)) :=
    ContMDiff.clm_bundle_apply (b := id) g.contMDiff X.contMDiff
  have hc : isClosed (ofCotangent θ hf) := by
    rw [isClosed]
    apply ContMDiffSection.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro q
    have hq : q = ![q 0, q 1] := by funext i; fin_cases i <;> rfl
    rw [hq, exteriorDerivative_ofCotangent_apply (leviCivitaConnection g) θ hf]
    change (cotangentCov (leviCivitaConnection g)).toFun θ x (q 0) (q 1) -
        (cotangentCov (leviCivitaConnection g)).toFun θ x (q 1) (q 0) +
        θ x ((leviCivitaConnection g).torsion x (q 0) (q 1)) = 0
    unfold θ
    rw [flat_deriv,flat_deriv,hx,hx,map_neg,map_neg,neg_apply,neg_apply,
      inner_ricciSharp,inner_ricciSharp,ricciTensor_symm g x (q 0) (q 1),
      leviCivitaConnection_torsion_eq_zero]
    simp
  obtain ⟨f,hs,hf'⟩ := exists_global_potential _ hc
  refine ⟨⟨f,hs⟩,fun x v => ?_⟩
  change mvfderiv (I := I) f x v = _
  rw [hf' x v,ofCotangent_apply]
  rfl

end Harnack.Steady
end AncientKRF
