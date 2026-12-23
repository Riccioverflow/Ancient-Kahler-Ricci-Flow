import KRFRank.Forms
import KRFRank.Connection

/-! # Rank comparison at all times and parallel Ricci kernel at negative times -/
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

set_option maxHeartbeats 1300000

open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open Set
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open CovariantDerivative

open scoped RealInnerProductSpace

variable [SigmaCompactSpace M] {F : AncientFlow I M}

theorem PastGauge.rank_and_invariance [ConnectedSpace M] (G : PastGauge F.S)
    (hk : F.Kahler J) (hb : F.HasBK J) :
    (∀ ⦃s t : ℝ⦄, s ≤ t → t ≤ 0 → ∀ x y, Module.finrank ℝ (G.pulled s x).range ≤
      Module.finrank ℝ (G.pulled t y).range) ∧
    (∀ t < 0, IsCovariantlyInvariantSubmoduleFamily (G.pullCov t) (fun y => (G.pulled t y).ker)) := by
  have hm := F.smooth
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : ℝ × M => (⟨p.2, G.pulled p.1 p.2⟩ :
        TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
      (Iic 0 ×ˢ univ) :=
    G.smooth_inv.clm_bundle_comp (F.sharp_smooth.clm_bundle_comp G.smooth)
  have hp (t : ℝ) (ht : t ≤ 0) (x : M) (v : TangentSpace I x) :
      0 ≤ (F.S.metric 0).inner x (G.pulled t x v) v := by
    rw [G.inner_pulled t ht, ← metricRicciAt_apply_eq_ricciTensor]
    exact ricci_nonneg (hk t ht) x (hb t ht x) _
  let C := fun t (x : M) (v w : TangentSpace I x) =>
    2 * curvatureRicciContractionAt (F.S.metric t) x (vec2 (G.U t x v) (G.U t x w))
  have hC (t : ℝ) (ht : t ≤ 0) (x : M) (v : TangentSpace I x) : 0 ≤ C t x v v :=
    mul_nonneg (by norm_num) ((hk t ht).contraction_bounds x (hb t ht x) _).1
  have hev (t : ℝ) (ht : t ≤ 0) (x : M) (m : Fin 2 → TangentSpace I x) :
      G.pulledForm t x m = (F.S.metric 0).inner x (G.pulled t x (m 0)) (m 1) := by
    have me : m = vec2 (m 0) (m 1) := by funext i; fin_cases i <;> rfl
    conv_lhs => rw [me]
    exact (G.form_eval t x _ _).trans (G.inner_pulled t ht x _ _).symm
  let h := F.S.metric 0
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
  have hc : ∀ t ≤ 0, @CovariantDerivative.IsMetricCompatible E _ _ H _ I M _ _ E _ _
      (TangentSpace I : M → Type _) _ sourceNorm sourceIP _ (G.pullCov t) _ _ _ _ := by
    intro t ht
    unfold pullCov metricCov
    exact isMetricCompatible_pullback_leviCivita (I := I) (F := E) (V := TangentSpace I)
      (F.S.metric t) (G.U t) ((G.slice t).of_le (by simp)) (fun x v w => G.iso t ht x v w)
  have heat := @RankMP.past_forms E _ _ _ H _ I M _ _ _ _ E _ _ _
    (TangentSpace I : M → Type _) _ sourceNorm sourceIP _ _ _ sourceRm
    F.S.metric G.pullCov G.pulled hm G.cov_smooth hc hs G.pulled_smooth_slice
    G.pulled_symm hp C hC G.pulledForm hev
    (fun t ht => G.form_heat F.onPast t ht (hk t ht.le) (hb t ht.le))
  refine ⟨fun _ _ hst ht x y => heat.rank_le hst ht x y, ?_⟩
  intro t ht
  obtain ⟨K,hk,hi,_⟩ := heat.parallel_kernel ht
  rw [show K.fiber = (fun y => (G.pulled t y).ker) from funext hk] at hi
  exact hi

theorem AncientFlow.past_rank [ConnectedSpace M] (hk : F.Kahler J) (hb : F.HasBK J) :
    (∀ ⦃s t : ℝ⦄, s ≤ t → t ≤ 0 → ∀ x y, ricciRank (F.S.metric s) x ≤ ricciRank (F.S.metric t) y) ∧
    (∀ t < 0, ParallelRicciKernel (F.S.metric t) J) := by
  obtain ⟨G⟩ := F.past_gauge
  obtain ⟨hr,hi⟩ := G.rank_and_invariance hk hb
  have hm {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0) (x y : M) :
      ricciRank (F.S.metric s) x ≤ ricciRank (F.S.metric t) y := by
    simpa only [ricciRank,G.rank_pulled] using hr hst ht x y
  refine ⟨fun _ _ => hm,fun t ht => ?_⟩
  exact (hk t ht.le).parallel_kernel_of_invariant (hb t ht.le)
    (fun x y => le_antisymm (hm le_rfl ht.le x y) (hm le_rfl ht.le y x))
    (G.kernel_invariant t (hi t ht))

end AncientKRF
end
