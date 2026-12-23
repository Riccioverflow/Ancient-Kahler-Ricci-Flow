import FullKRF.RealKernel

/-! # The kernel of a parallel nonnegative Ricci tensor -/
noncomputable section
open Bundle Manifold CovariantDerivative
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF.Paper
set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M} {f : C^∞⟮I, M; ℝ⟯}

theorem parallel_ricci_kernel [ConnectedSpace M]
    (h : metricNabla0S g (metricRicci g) = 0) (hrc : ∀ x, RealPropagation.RicNonneg g x) :
    (∀ x y, ricciRank g x = ricciRank g y) ∧
    IsCovariantlyInvariantSubmoduleFamily (leviCivitaConnection g)
      (fun y => (ricciSharp g y).ker) := by
  have hsym (x : M) (v w : TangentSpace I x) :
      g.inner x (ricciSharp g x v) w = g.inner x v (ricciSharp g x w) := by
    rw [g.symm x v,inner_ricciSharp,inner_ricciSharp,ricciTensor_symm]
  have hpos (x : M) (v : TangentSpace I x) : 0 ≤ g.inner x (ricciSharp g x v) v := by
    rw [inner_ricciSharp,← metricRicciAt_apply_eq_ricciTensor]
    exact hrc x v
  have hq (x : M) (m : Fin 2 → TangentSpace I x) :
      metricRicci g x m = g.inner x (ricciSharp g x (m 0)) (m 1) := by
    rw [inner_ricciSharp,← metricRicciAt_apply_eq_ricciTensor]
    have hm : m = vec2 (I := I) (m 0) (m 1) := by funext i; fin_cases i <;> rfl
    conv_lhs => rw [hm]
    rfl
  have hz : Continuous (fun x : M => (TotalSpace.mk' E x (0 : TangentSpace I x) :
      TangentBundle I M)) := (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯).contMDiff.continuous
  have ha := ricciSharp_contMDiff g
  have hl (x : M) (v : TangentSpace I x) :
      rawBundleConnLap g ((leviCivitaConnection g).multilinear 2)
        (fun y => metricRicci g y) x (fun _ => v) +
      ((leviCivitaConnection g).multilinear 2) (fun y => metricRicci g y)
        x 0 (fun _ => v) ≤ metricRicci g x (fun _ => v) := by
    have hz' := covDiv0SField_sub g (metricNabla0S g (metricRicci g))
      (metricNabla0S g (metricRicci g))
    rw [sub_self,sub_self] at hz'
    rw [rawBundleConnLap_multilinear_eq_roughLap0SField,roughLap0SField,h,hz',
      map_zero,zero_apply,add_zero]
    change (0 : ℝ) ≤ _
    rw [hq]
    exact hpos x v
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
    (ricciSharp g) ha hsym hpos (fun _ => 0) hz (fun y => metricRicci g y) hq hl
  exact hr

end AncientKRF.Paper
end
