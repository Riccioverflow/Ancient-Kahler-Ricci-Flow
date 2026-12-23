import FullKRF.ComponentBounds
import FullKRF.WindowEndpoint
import FullKRF.Growth
import FullKRF.RealMinimum
import DifferentialGeometry.Geometry.Neck.NeckCurvatureNorm

/-! # A single Type-I constant on all connected components -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open TopologicalSpace
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Metric.Family

/-- Restrict the flow and all four Kähler solution conditions to a clopen set. -/
theorem open_solution [NeZero n] (h : F.KappaSolution J κ) (U : Opens M)
    [SigmaCompactSpace U] [Nonempty U] (hU : IsClosed (U : Set M)) :
    ∃ L : AncientFlow (𝓡 n) U, L.KappaSolution (restrictComplex J U) κ ∧
      ∀ t, L.S.metric t = (F.S.metric t).restrictOpen U := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : IsManifold (𝓡 n) 2 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let S : SolutionFamily (I := 𝓡 n) (M := U) := ⟨fun t => (F.S.metric t).restrictOpen U⟩
  have hs : IsSolutionOn S (RealTimeInterval.infiniteClosed 0 0 le_rfl) :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_restrictOpen
      F.S F.onPast U
  have hj : JointSmooth S (Iic 0) := by
    intro p hp
    have ht : p.1 ≤ 0 := hp.1
    have h := solution_metricCLMSection_contMDiffOn_closed S hs
      (a := p.1-2) (c := p.1-1) (b := 0) (by linarith) (by linarith)
      (fun _ h => h.2) (fun _ h => h.2)
    apply (h p ⟨⟨by linarith,ht⟩,trivial⟩).mono_of_mem_nhdsWithin
    have hu : {q : ℝ × U | p.1-1 < q.1} ∈ 𝓝 p :=
      continuousAt_fst (Ioi_mem_nhds (show p.1-1 < p.1 by linarith))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hu] with q hq hq'
    exact ⟨⟨le_of_lt hq',hq.1⟩,trivial⟩
  let L : AncientFlow (𝓡 n) U :=
    { S := S
      complete := fun _ ht => (F.complete _ ht).restrictOpen U hU
      smooth := hj
      equation := fun _ ht x v w =>
        DifferentialGeometry.RicciFlow.Evolution.Metric.ancient_metric_hasDerivWithinAt
          S hs rfl rfl ht x v w }
  refine ⟨L,⟨fun _ ht => open_kahler (h.kahler _ ht) U,
    fun _ ht z => open_bk U z (h.bk _ ht z.val),?_,
    fun _ ht => open_noncollapsed (h.nc _ ht) U hU⟩,fun _ => rfl⟩
  obtain ⟨C,hC,hb⟩ := h.bounded
  refine ⟨C,hC,?_⟩
  intro t ht z
  change rmNorm ((F.S.metric t).restrictOpen U) z ≤ C
  unfold rmNorm
  rw [Neck.rmNormSq_restrictOpen]
  exact hb t ht z.val

/-- Only constancy on a neighborhood is needed in the scalar evolution estimate. -/
theorem local_minimum [NeZero n] (h : F.KappaSolution J κ) (x : M)
    (ht : t ≤ 0) : IsLocalMin (F.S.scalar t) x := by
  let U := connectedComponentOpen (I := 𝓡 n) x
  have hu : IsClosed (U : Set M) := isClosed_connectedComponent
  let : SigmaCompactSpace U := hu.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  let : ConnectedSpace U := connectedComponentOpen_connectedSpace (I := 𝓡 n) x
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  obtain ⟨L,hL,he⟩ := open_solution h U hu
  let p : U := connectedComponentPoint (I := 𝓡 n) x
  filter_upwards [U.isOpen.mem_nhds p.property] with y hy
  have hs := hL.theorem_3_3.scalar_constant ht p ⟨y,hy⟩
  change metricScalarAt (L.S.metric t) p = metricScalarAt (L.S.metric t) ⟨y,hy⟩ at hs
  rw [he,RicciRestriction.metricScalarAt_restrictOpen,
    RicciRestriction.metricScalarAt_restrictOpen] at hs
  exact hs.le

/-- Lemma 3.2 without a connectedness assumption. The initial bound and
dimension are global, and no supremum over component constants is needed. -/
theorem lemma_3_2_all (h : F.KappaSolution J κ) : F.IsTypeI := by
  obtain ⟨B,hB,hb⟩ := h.bounded
  refine ⟨1+B+(n:ℝ)^3,by positivity,?_⟩
  intro r hr x
  rw [le_div_iff₀ (by positivity : 0 < 1 + |r|),mul_add,mul_one]
  suffices he : rmNorm (F.S.metric r) x * |r| ≤ (n:ℝ)^3 by
    linarith only [hb r hr x,he]
  rcases hr.eq_or_lt with rfl|hr
  · rw [abs_zero,mul_zero]
    positivity
  have hu := (h.curvature hr.le x).2
  rw [finrank_euclideanSpace_fin] at hu
  by_cases hn : n = 0
  · rw [show (n:ℝ) = 0 by exact_mod_cast hn] at hu ⊢
    norm_num at hu ⊢
    exact mul_nonpos_of_nonpos_of_nonneg hu (abs_nonneg r)
  let : NeZero n := ⟨hn⟩
  have hm : ∀ s < (0:ℝ), IsLocalMin (F.S.scalar s) x := fun _ hs => local_minimum h x hs.le
  have hp := abs_pos.mpr hr.ne
  have hl := (le_div_iff₀ hp).mp (minimum_scalar_bound F hm hr)
  exact (mul_le_mul_of_nonneg_right hu hp.le).trans (by
    linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (n:ℝ))])

end Paper
end AncientKRF
end
