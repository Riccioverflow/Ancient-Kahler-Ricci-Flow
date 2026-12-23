import KRFParallel.Coordinates

/-!
# Intrinsic parallelism and the matrix equation

The forward direction tests constant coordinate vectors. The converse
uses the Fréchet product rule for the matrix applied to a variable vector.
-/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
namespace AncientKRF.Parallel
set_option maxHeartbeats 1200000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {a x : M} {g : SmoothRiemannianMetric I M} {K : TangentJ I M}

omit [T2Space M] in
theorem ParallelAt.matrix_smooth (h : ParallelAt g K x)
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) a) :
    ContDiffAt ℝ ∞ (matrix K a) (extChartAt I a x) := by
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  intro w
  rw [contDiffWithinAt_univ,← matrix_fixed]
  exact (vector_smooth_iff hx _).mp (h _ (fixed_smooth hx w)).1

theorem ParallelAt.column (h : ParallelAt g K x)
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) a) (v w : E) :
    fderiv ℝ (fun y => matrix K a y w) (extChartAt I a x) v =
      action (gamma g a (extChartAt I a x)) (matrix K a (extChartAt I a x)) v w := by
  have hs := fixed_smooth hx w
  obtain ⟨hk,hp⟩ := h _ hs
  have H := congrArg (trivToE I a x) (hp (trivFromE I a x v))
  rw [← matrix_vector K hx,vector_nabla g hx hk,vector_nabla g hx hs.self_of_nhds,
      matrix_fixed,to_from hx,(fixed_vector hx w).fderiv_eq,
      fderiv_const_apply,(fixed_vector hx w).eq_of_nhds] at H
  simp only [zero_apply,zero_add] at H
  exact eq_sub_of_add_eq H

theorem ParallelAt.equation (h : ParallelAt g K x)
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) a) :
    HasFDerivAt (matrix K a)
      (action (gamma g a (extChartAt I a x)) (matrix K a (extChartAt I a x)))
      (extChartAt I a x) := by
  have hd := (h.matrix_smooth hx).differentiableAt (by simp)
  have he : fderiv ℝ (matrix K a) (extChartAt I a x) =
      action (gamma g a (extChartAt I a x)) (matrix K a (extChartAt I a x)) := by
    ext v w
    have hcol := h.column hx v w
    have happ := ((ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp _
      hd.hasFDerivAt).fderiv
    exact (congrArg (fun T : E →L[ℝ] E => T v) happ).symm.trans hcol
  rw [← he]
  exact hd.hasFDerivAt

theorem equation_on_chart {y : E} (hy : y ∈ region I a)
    (h : ParallelAt g K ((extChartAt I a).symm y)) :
    HasFDerivAt (matrix K a) (action (gamma g a y) (matrix K a y)) y := by
  have he := h.equation (inverse_good hy)
  rw [(extChartAt I a).right_inv (interior_subset hy)] at he
  exact he

theorem parallel_of_equation (hx : x ∈ chartLeviCivitaGoodSet (I := I) a)
    (h : ContDiffAt ℝ ∞ (matrix K a) (extChartAt I a x))
    (hd : HasFDerivAt (matrix K a)
      (action (gamma g a (extChartAt I a x)) (matrix K a (extChartAt I a x)))
      (extChartAt I a x)) : ParallelAt g K x := by
  intro Y hY
  have hy := (vector_smooth_iff hx _).mp hY.self_of_nhds
  have hp := matrix_product K hx Y
  have hs := (vector_smooth_iff hx _).mpr
    ((h.clm_apply hy).congr_of_eventuallyEq hp)
  refine ⟨hs,fun u => ?_⟩
  have hprod := (hd.clm_apply (hy.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hi : Function.Injective (trivToE I a x) :=
    Function.LeftInverse.injective (g := trivFromE I a x) (from_to hx)
  apply hi
  rw [← matrix_vector K hx,vector_nabla g hx hs,vector_nabla g hx hY.self_of_nhds,
    hp.fderiv_eq,hp.eq_of_nhds,hprod]
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,action_apply,map_add]
  abel

end AncientKRF.Parallel
