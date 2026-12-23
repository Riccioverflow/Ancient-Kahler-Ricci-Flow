import KRFSplitting.RankMP
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.TerminalKernel

/-! # A smooth parallel null bundle at every time of a positive heat system. -/
noncomputable section
open Bundle Set CovariantDerivative Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open PositiveSystem

namespace AncientKRF.RankMP

set_option maxHeartbeats 1100000

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

variable [I.Boundaryless] [ConnectedSpace M]
variable {g : ℝ → SmoothRiemannianMetric I M} {cov : ℝ → CovariantDerivative I F V}
    {A : ℝ → ∀ x, V x →L[ℝ] V x}

theorem PositiveHeat.parallel_kernel (h : PositiveHeat g cov A) (t : ℝ) :
    ∃ K : ContMDiffVectorSubbundle (I := I) (F := F) (V := V) (n := ∞),
      (∀ x, K.fiber x = (A t x).ker) ∧
      IsCovariantlyInvariantSubmoduleFamily (cov t) K.fiber ∧
      (cov t).IsParallelSet {p : TotalSpace F V | p.2 ∈ K.fiber p.1} := by
  classical
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  let a : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯ :=
    fun s => ⟨A s, h.smooth.comp ((contMDiff_const (c := s)).prodMk contMDiff_id)⟩
  let _ : ∀ z, FiniteDimensional ℝ (V z) := fun z => VectorBundle.finiteDimensional ℝ F V z
  let k := Module.finrank ℝ F - Module.finrank ℝ (A t p).range
  have hker (x : M) : Module.finrank ℝ (A t x).ker = k := by
    have hd := VectorBundle.finrank_eq ℝ F V x
    have hr := le_antisymm (h.rank_le (le_refl t) x p) (h.rank_le (le_refl t) p x)
    have hsum := (A t x).toLinearMap.finrank_range_add_finrank_ker
    unfold k
    omega
  let _ := h.regular t
  choose B hb hd using h.evolution t
  obtain ⟨K,_,hf,hi,hp,_⟩ := exists_parallel_kernel_at_right_endpoint_of_constant_rank
    (g t) (cov t) (h.compatible t) a (sub_lt_self t zero_lt_one)
    (fun s _ => h.positive s) (fun _ => 0) B (fun x v _ => hb x v)
    (by
      intro x
      rw [map_zero, add_zero]
      exact (hd x).hasDerivWithinAt) k hker
  exact ⟨K,hf,hi,hp⟩

end AncientKRF.RankMP
