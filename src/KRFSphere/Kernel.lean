import KRFSphere.Drift
import KRFSphere.StationaryForms
import KRFSplitting.Distribution
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # The Ricci kernel of a connected Kähler shrinker of nonnegative bisectional curvature -/
noncomputable section
open Bundle Manifold CovariantDerivative
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF.Sphere
set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M} {f : C^∞⟮I, M; ℝ⟯}

theorem parallel_ricci_kernel [ConnectedSpace M]
    (hs : gradientRicciSoliton g f 1) (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) :
    ParallelRicciKernel g J := by
  have hsym (x : M) (v w : TangentSpace I x) :
      g.inner x (ricciSharp g x v) w = g.inner x v (ricciSharp g x w) := by
    rw [g.symm x v,inner_ricciSharp,inner_ricciSharp,ricciTensor_symm]
  have hpos (x : M) (v : TangentSpace I x) : 0 ≤ g.inner x (ricciSharp g x v) v := by
    rw [inner_ricciSharp,← metricRicciAt_apply_eq_ricciTensor]
    exact ricci_nonneg hk x (hb x) v
  have hq (x : M) (m : Fin 2 → TangentSpace I x) :
      metricRicci g x m = g.inner x (ricciSharp g x (m 0)) (m 1) := by
    rw [inner_ricciSharp,← metricRicciAt_apply_eq_ricciTensor]
    have hm : m = vec2 (I := I) (m 0) (m 1) := by funext i; fin_cases i <;> rfl
    conv_lhs => rw [hm]
    rfl
  let Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨gradFun g f,fun x => gradientFun_contMDiffAt g (f.contMDiff x)⟩
  have hz : Continuous (fun x : M => (TotalSpace.mk' E x (-gradFun g f x) : TangentBundle I M)) :=
    (-Y).contMDiff.continuous
  have ha := ricciSharp_contMDiff g
  have hl := ricci_drift hs hk hb
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let sourceNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := sourceNorm
  let : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) :=
    fun y => (sourceNorm y).toSeminormedAddCommGroup
  let sourceIP : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
    fun y => Bundle.instInnerProductSpaceReal y
  let : ∀ y : M, NormedSpace ℝ (TangentSpace I y) := fun _ => InnerProductSpace.toNormedSpace
  let sourceRm : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  have hc : @CovariantDerivative.IsMetricCompatible E _ _ H _ I M _ _ E _ _
      (TangentSpace I : M → Type _) _ sourceNorm sourceIP _ (leviCivitaConnection g) _ _ _ _ :=
    CovariantDerivative.isMetricCompatible_leviCivitaConnection I (M := M)
  have hr := @RankMP.stationary_forms E _ _ _ H _ I M _ _ _ _ E _ _ _
    (TangentSpace I : M → Type _) _ sourceNorm sourceIP _ _ _ sourceRm _ _
    g (leviCivitaConnection g) (leviCivitaConnection_contMDiffCovariantDerivative g) hc
    (ricciSharp g) ha hsym hpos (fun x => -gradFun g f x) hz (fun y => metricRicci g y) hq hl
  exact hk.parallel_kernel_of_invariant hb hr.1 hr.2

end AncientKRF.Sphere
end
