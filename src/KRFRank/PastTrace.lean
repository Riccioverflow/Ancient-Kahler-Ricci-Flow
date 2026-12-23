import KRFRank.PastPreservation
import KRFStrong.Peak
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.SlabScalarLowerBarrier

/-! # Pointwise monotonicity without a volume bound on the factor -/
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

namespace Harnack.Past
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
local notation "N" => Module.finrank ℝ E
local notation "Idx" => Fin (Module.finrank ℝ E)
variable [SigmaCompactSpace M]


open Harnack.Ancient Harnack.Strong Jets DifferentialGeometry.Analysis.Calculus
variable [ConnectedSpace M] [T2Space (TangentBundle I M)] [NeZero (Module.finrank ℝ E)]

theorem paired_nonneg (h : DataOnPast S J)
    (t : ℝ) (ht : t < 0) (x : M) (w v : TangentSpace I x) :
    0 ≤ (unshifted (S.metric t) (h.kahler t) x).pair (J x) w v := by
  apply hamilton_ancient_trace_limit (t := t) (c := ricciTensor (S.metric t) x w w)
  · intro a ha
    rw [← shifted_pair S ha]
    exact finite h ha ht x w v
  · rw [← metricRicciAt_apply_eq_ricciTensor]
    exact ricci_nonneg (h.kahler t) x (h.bk t x) w

theorem equality (h : DataOnPast S J)
    (t : ℝ) (ht : t < 0) (x : M) (v : TangentSpace I x) :
    0 ≤ traceValue S t x v ∧
      (traceValue S t x v = 0 ↔
        ∀ w, (unshifted (S.metric t) (h.kahler t) x).pair (J x) w v = 0) := by
  obtain ⟨e,_,he,_⟩ := (h.kahler t).ricci_eigenframe x (h.bk t x)
  rw [← trace_eq h.solution ht (h.kahler t) x e he v]
  have pos := fun w => paired_nonneg h t ht x w v
  exact ⟨Finset.sum_nonneg fun _ _ => pos _,
    Data.all_null _ _ _ e pos, fun hz => Finset.sum_eq_zero fun _ _ => hz _⟩

theorem scalar_mono (h : DataOnPast S J) (x : M) :
    MonotoneOn (fun s => S.scalar s x) (Iic (0:ℝ)) := by
  have hc : ContinuousOn (fun s => S.scalar s x) (Iic (0:ℝ)) :=
    h.solution.scalarCont.comp (f := fun s => (s,x))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs,mem_univ _⟩)
  apply monotoneOn_of_deriv_nonneg (convex_Iic _) hc
  · intro t ht
    rw [interior_Iic] at ht
    exact ((scalarEvolutionEquationOn_of_isSolutionOn S h.solution ⟨t,ht⟩ x).hasDerivAt
      (Iic_mem_nhds ht)).differentiableAt.differentiableWithinAt
  intro t ht
  rw [interior_Iic] at ht
  rw [← time_zero_test S x t]
  exact (equality h t ht x 0).1

end Harnack.Past

open Set Filter Harnack.Past
open scoped Topology
variable [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
  [NeZero (Module.finrank ℝ E)] {F : AncientFlow I M}

theorem AncientFlow.scalar_monotone_of_bounded (hk : F.Kahler J) (hn : F.HasBK J)
    (hc : F.UniformCurvature) (x : M) :
    MonotoneOn (fun s => F.S.scalar s x) (Iic (0:ℝ)) := by
  have hm (s t : ℝ) (hst : s ≤ t) (ht : t < 0) : F.S.scalar s x ≤ F.S.scalar t x := by
    have hl := sub_nonpos.mpr hst
    have h := scalar_mono (data hk hn hc ht) x (show s-t ∈ Iic (0:ℝ) from hl)
      (show (0:ℝ) ≤ 0 from le_rfl) hl
    change F.S.scalar (t + min (s-t) 0) x ≤ F.S.scalar (t + min 0 0) x at h
    simpa only [min_eq_left hl,min_self,add_sub_cancel,add_zero] using h
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl|hst
  · exact le_rfl
  have hcont : ContinuousOn (fun r => F.S.scalar r x) (Iic (0:ℝ)) :=
    F.onPast.scalarCont.comp (f := fun r => (r,x))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hr,mem_univ _⟩)
  apply ge_of_tendsto ((hcont t ht).tendsto.mono_left
    (nhdsWithin_mono _ (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr ht))))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)]
    with r hr hsr using hm s r (le_of_lt hsr) (lt_of_lt_of_le hr ht)

end AncientKRF
end
