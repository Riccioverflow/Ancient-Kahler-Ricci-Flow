import KRFSplitting.Distribution
import KRFSplitting.System

/-! # The spatial splitting distribution obtained under failure of Type I. -/
noncomputable section
open Bundle Manifold Set CovariantDerivative
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
namespace AncientKRF
set_option maxHeartbeats 1200000
universe u

attribute [local instance] PeakFlow.topology PeakFlow.charted PeakFlow.smooth PeakFlow.t2
  PeakFlow.sigmaCompact PeakFlow.simply

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {κ : ℝ}

open DifferentialGeometry.Geometry.Metric.TensorInner

theorem PeakFlow.rank_pos (P : PeakFlow.{u} I κ) : 0 < ricciRank (P.S.metric 0) P.p := by
  by_contra! hz
  have hr := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
  have h0 : (ricciSharp (P.S.metric 0) P.p).toLinearMap = 0 :=
    LinearMap.range_eq_bot.mp hr
  obtain ⟨b,_,hb,_⟩ := (P.solution.kahler 0).ricci_eigenframe P.p (P.solution.bk 0 P.p)
  have hp := P.peak.peak
  change metricScalarAt (P.S.metric 0) P.p = 1 at hp
  rw [metricScalarAt_eq_sum_ricciTensor_orthonormal _ b hb,
    Finset.sum_eq_zero (fun i _ => ?_)] at hp
  · exact zero_ne_one hp
  · rw [← inner_ricciSharp, show ricciSharp (P.S.metric 0) P.p (b i) = 0 from
      DFunLike.congr_fun h0 (b i), map_zero]
    rfl

structure SliceRanks (P : PeakFlow.{u} I κ) : Prop where
  positive : 0 < ricciRank (P.S.metric 0) P.p
  monotone : ∀ s t, s ≤ t → ∀ x y, ricciRank (P.S.metric s) x ≤ ricciRank (P.S.metric t) y
  left : ∀ t, ∃ a < t, ∀ s ∈ Ioc a t, ∀ x y,
    ricciRank (P.S.metric s) x = ricciRank (P.S.metric t) y
  parallel : ∀ t, ParallelRicciKernel (P.S.metric t) P.J

theorem PeakFlow.slice_ranks (P : PeakFlow.{u} I κ) : SliceRanks P := by
  obtain ⟨m,l,k⟩ := P.solution.ricci_rank
  exact ⟨P.rank_pos,m,l,k⟩

end

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

theorem AncientFlow.KappaSolution.peak_ricci_rank [ConnectedSpace M]
    (h : F.KappaSolution J κ) (fail : ¬ F.IsTypeI) :
    ∃ P : PeakFlow.{u} (𝓡 n) κ, SliceRanks P := by
  obtain ⟨P⟩ := h.peak_cover fail
  exact ⟨P, P.slice_ranks⟩

end AncientKRF
