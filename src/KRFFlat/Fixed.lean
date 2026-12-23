import KRFFlat.Ricci
import KRFSplitting.Slice

/-! # Common null directions of the lifted eternal flow under failure of Type I. -/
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

  [NeZero (Module.finrank ℝ E)]

structure FixedDirections (P : PeakFlow.{u} I κ) : Prop where
  slices : SliceRanks P
  common : CommonKernel P.S
  positive_rank : ∀ t x, 0 < ricciRank (P.S.metric t) x
  fixed_pairing : ∀ t (x : P.M) (v : TangentSpace I x),
    v ∈ (ricciSharp (P.S.metric 0) x).ker → ∀ w,
      (P.S.metric t).inner x v w = (P.S.metric 0).inner x v w
  positive_off_kernel : ∀ t (x : P.M) (v : TangentSpace I x),
    v ∉ (ricciSharp (P.S.metric 0) x).ker → 0 < ricciTensor (P.S.metric t) x v v

theorem PeakFlow.fixed_directions (P : PeakFlow.{u} I κ) : FixedDirections P := by
  have C := P.solution.common_kernel
  refine ⟨P.slice_ranks, C, fun t x => P.rank_pos.trans_eq (C.rank 0 t P.p x), ?_, ?_⟩
  · intro t x v hv w
    have hd (s : ℝ) : HasDerivAt (fun r => (P.S.metric r).inner x v w) 0 s := by
      apply (P.solution.equation s x v w).congr_deriv
      have mem : v ∈ (ricciSharp (P.S.metric s) x).ker := by rwa [← C.fixed 0 s x]
      have eq : ricciSharp (P.S.metric s) x v = 0 := mem
      rw [metricRicciAt_apply_eq_ricciTensor, ← inner_ricciSharp,eq,map_zero]
      simp
    exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
  · intro t x v hv
    have k := P.solution.kahler t
    have b := P.solution.bk t x
    have hn := ricci_nonneg k x b v
    rw [metricRicciAt_apply_eq_ricciTensor] at hn
    refine hn.lt_of_ne fun eq => hv ?_
    rw [C.fixed 0 t x, k.sharp_null_iff x b]
    exact eq.symm

end

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

theorem AncientFlow.KappaSolution.peak_fixed_directions [ConnectedSpace M]
    (h : F.KappaSolution J κ) (fail : ¬ F.IsTypeI) :
    ∃ P : PeakFlow.{u} (𝓡 n) κ, FixedDirections P := by
  obtain ⟨P⟩ := h.peak_cover fail
  exact ⟨P, P.fixed_directions⟩

end AncientKRF
