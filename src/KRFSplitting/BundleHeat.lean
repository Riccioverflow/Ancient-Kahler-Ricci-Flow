import KRFSplitting.FormRank
import KRFSplitting.Transport
import DifferentialGeometry.Geometry.Connection.LeviCivita.Pullback

/-! # Rank and spatial invariance for the Ricci kernel in the Uhlenbeck gauge. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 450000

open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open Set
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open CovariantDerivative

namespace RicciGauge
variable (G : RicciGauge S)

open scoped RealInnerProductSpace

omit [I.Boundaryless] [CompleteSpace E] in
theorem cov_smooth (t : ℝ) : ContMDiffCovariantDerivative (G.pullCov t) ∞ := by
  exact ContMDiffCovariantDerivative.pullbackFiberwiseLinearEquiv
    (fun x => (G.U t x).toLinearEquiv) (G.smooth_slice t).clm_bundle_map
    (G.smooth_slice_inv t).clm_bundle_map (leviCivitaConnection (S.metric t))

theorem pulled_smooth_slice (hs : IsSolutionOn S (RealTimeInterval.univ 0)) (t : ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x : M => (⟨x, G.pulled t x⟩ :
      TotalSpace (E →L[ℝ] E) (fun y => TangentSpace I y →L[ℝ] TangentSpace I y))) :=
  (G.pulled_smooth hs).comp ((contMDiff_const (c := t)).prodMk contMDiff_id)


theorem rank_and_invariance [ConnectedSpace M] [SigmaCompactSpace M]
    (he : EternalKappaSolution S J κ) :
    (∀ s t, s ≤ t → ∀ x y, Module.finrank ℝ (G.pulled s x).range ≤
      Module.finrank ℝ (G.pulled t y).range) ∧
    (∀ t, ∃ a < t, ∀ s ∈ Ioc a t, ∀ x y,
      Module.finrank ℝ (G.pulled s x).range = Module.finrank ℝ (G.pulled t y).range) ∧
    (∀ t, IsCovariantlyInvariantSubmoduleFamily (G.pullCov t) (fun y => (G.pulled t y).ker)) := by
  have hm := he.smooth
  rw [JointSmooth, univ_prod_univ, contMDiffOn_univ] at hm
  let C := fun t (x : M) (v w : TangentSpace I x) =>
    2 * curvatureRicciContractionAt (S.metric t) x (vec2 (G.U t x v) (G.U t x w))
  have hC (t : ℝ) (x : M) (v : TangentSpace I x) : 0 ≤ C t x v v :=
    mul_nonneg (by norm_num) ((he.kahler t).contraction_bounds x (he.bk t x) _).1
  have hev (t : ℝ) (x : M) (m : Fin 2 → TangentSpace I x) :
      G.pulledForm t x m = (S.metric 0).inner x (G.pulled t x (m 0)) (m 1) := by
    have me : m = vec2 (m 0) (m 1) := by funext i; fin_cases i <;> rfl
    conv_lhs => rw [me]
    exact (G.form_eval t x _ _).trans (G.inner_pulled t x _ _).symm
  let h := S.metric 0
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h.toRiemannianMetric⟩
  let sourceNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := sourceNorm
  let : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) :=
    fun y => (sourceNorm y).toSeminormedAddCommGroup
  let sourceIP : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
    fun y => Bundle.instInnerProductSpaceReal y
  let : ∀ y : M, NormedSpace ℝ (TangentSpace I y) := fun _ => InnerProductSpace.toNormedSpace
  let sourceRm : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I) :=
    ⟨h.inner, h.contMDiff, fun _ _ _ => rfl⟩
  have hc : ∀ t, @CovariantDerivative.IsMetricCompatible E _ _ H _ I M _ _ E _ _
      (TangentSpace I : M → Type _) _ sourceNorm sourceIP _ (G.pullCov t) _ _ _ _ := by
    intro t
    unfold pullCov metricCov
    exact isMetricCompatible_pullback_leviCivita (I := I) (F := E) (V := TangentSpace I)
      (S.metric t) (G.U t) ((G.smooth_slice t).of_le (by simp)) (fun x v w => G.iso t x v w)
  have heat := @RankMP.from_forms E _ _ _ H _ I M _ _ _ _ E _ _ _
    (TangentSpace I : M → Type _) _ sourceNorm sourceIP _ _ _ sourceRm
    S.metric G.pullCov G.pulled hm G.cov_smooth hc (G.pulled_smooth he.solution)
    G.pulled_symm (G.pulled_nonneg he) C hC G.pulledForm hev (G.form_heat he)
  refine ⟨fun _ _ ht x y => heat.rank_le ht x y, heat.left_interval, ?_⟩
  intro t
  obtain ⟨K,hk,hi,_⟩ := heat.parallel_kernel t
  rw [show K.fiber = (fun y => (G.pulled t y).ker) from funext hk] at hi
  exact hi

end RicciGauge
end AncientKRF
