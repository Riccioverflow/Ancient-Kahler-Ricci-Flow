import FullKRF.RicNonneg
import KRFSplitting.Reaction
import DifferentialGeometry.Geometry.Connection.Laplacian.CovariantTensor
import DifferentialGeometry.Geometry.Metric.RicciSoliton.WeightedRicci
import KRFSphere.StationaryForms
import KRFSplitting.Distribution
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # The parallel Ricci kernel of a real shrinker under nonnegative sectional curvature -/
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

theorem ricci_drift (hs : gradientRicciSoliton g f 1)
    (hrc : ∀ x, RealPropagation.RicNonneg g x)
    (hp : ∀ x v w, 0 ≤ paperRm g x v w v w) (x : M) (v : TangentSpace I x) :
    rawBundleConnLap g ((leviCivitaConnection g).multilinear 2)
      (fun y => metricRicci g y) x (fun _ => v) +
    ((leviCivitaConnection g).multilinear 2) (fun y => metricRicci g y)
      x (-gradFun g f x) (fun _ => v) ≤ metricRicci g x (fun _ => v) := by
  have he : (fun _ : Fin 2 => v) = vec2 (I := I) v v := by funext i; fin_cases i <;> rfl
  rw [he,map_neg,neg_apply,← sub_eq_add_neg,
    rawBundleConnLap_multilinear_eq_roughLap0SField]
  have h0 := gradientRicciSoliton_weightedRoughLaplacian_ricci hs x
  have hw : weightedRoughLaplacian0S g f (metricRicci g) x (vec2 v v) =
      roughLap0SField g (metricRicci g) x (vec2 v v) -
      (leviCivitaConnection g).multilinear 2 (fun y => metricRicci g y)
        x (gradFun g f x) (vec2 v v) := by
    rw [← TensorNabla.totalNabla0SFun_apply_eq_multilinear]
    rfl
  rw [← hw,h0,one_smul,two_smul,TensorField.Tensor0SSpace.sub_apply,add_apply]
  have hc : 0 ≤ curvatureRicciContractionAt g x (vec2 v v) := by
    obtain ⟨e,ρ,he,hd,hn,_⟩ := (hrc x).eigenframe
    rw [contraction_in_eigenframe g x e ρ he hd]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hn i) (hp _ _ _)
  exact sub_le_self _ (add_nonneg hc hc)

theorem invariant_real_kernel [ConnectedSpace M]
    (hs : gradientRicciSoliton g f 1) (hrc : ∀ x, RealPropagation.RicNonneg g x)
    (hp : ∀ x v w, 0 ≤ paperRm g x v w v w) :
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
  let Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨gradFun g f,fun x => gradientFun_contMDiffAt g (f.contMDiff x)⟩
  have hz : Continuous (fun x : M => (TotalSpace.mk' E x (-gradFun g f x) : TangentBundle I M)) :=
    (-Y).contMDiff.continuous
  have ha := ricciSharp_contMDiff g
  have hl := ricci_drift hs hrc hp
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
  exact hr

end AncientKRF.Paper
end
