import KRFParallel.Limit
import KRFReduction.Barrier
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.ScalarPositivity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.SlabScalarLowerBarrier

/-!
# Compact obstruction in revised Lemma 3.2

The compact obstruction uses only the scalar equation on an eternal
solution. A nonnegative initial slice with one positive point suffices.
-/
noncomputable section
open Bundle Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.TimeInterval
namespace AncientKRF
set_option maxHeartbeats 900000

namespace Reduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {S : SolutionFamily (I := I) (M := M)}

theorem scalar_min_derivative (hs : IsSolutionOn S (RealTimeInterval.univ 0))
    (t : ℝ) (x : M) (hm : IsLocalMin (S.scalar t) x) :
    ∃ d, HasDerivAt (fun s => S.scalar s x) d t ∧
      2 * (1 / (Module.finrank ℝ E : ℝ)) * S.scalar t x ^ 2 ≤ d := by
  let G := Metric.Family.flowG S
  have hr := (smoothOfSolution S hs).scalarRegular
  have hspace := hr.scalar_space t (Set.mem_univ _)
  have hgrad := hr.scalar_grad t (Set.mem_univ _) x
  have hl : 0 ≤ Family.laplacianAt G t (S.scalar t) x :=
    Family.laplacian_nonnegative_at_spatial_min_family G t hm (hspace x)
      (Eventually.of_forall hspace) hgrad
  have he := scalarEvolutionEquationOn_of_isSolutionOn S hs ⟨t,Set.mem_univ _⟩ x
  refine ⟨Family.laplacianAt G t (S.scalar t) x + 2 * Metric.Family.ricciNorm S t x,
    hasDerivWithinAt_univ.mp he, ?_⟩
  rw [mul_assoc]
  exact le_add_of_nonneg_of_le hl (mul_le_mul_of_nonneg_left
    (ricciNorm_ge_scalar_sq_div_finrank S t x) (by norm_num))

theorem not_compact_of_scalar [ConnectedSpace M]
    (hs : IsSolutionOn S (RealTimeInterval.univ 0)) (hn : ∀ x, 0 ≤ S.scalar 0 x)
    {p : M} (hp : 0 < S.scalar 0 p) : ¬ CompactSpace M := by
  intro hcompact
  have hsm := smoothOfSolution S hs
  have hpos (t : ℝ) (ht : 1 ≤ t) (x : M) : 0 < S.scalar t x :=
    scalar_curvature_positive_of_nonnegative_initial S hsm (lt_of_lt_of_le zero_lt_one ht)
      (Set.subset_univ _) (Set.subset_univ _) hn hp x
  have hcont : Continuous (fun q : ℝ × M => S.scalar q.1 q.2) := by
    rw [← continuousOn_univ]
    exact hs.scalarCont.mono (fun q _ => ⟨Set.mem_univ _,Set.mem_univ _⟩)
  have hd : 0 < (Module.finrank ℝ E : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  exact no_positive_future (u := S.scalar) (a := 1)
    (one_div_pos.mpr hd) hcont hpos (fun t _ => scalar_min_derivative hs t)

end Reduction

namespace Eternal
universe u
variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}
  {B : Blowups F J κ 1} {c : Seed B}

theorem RealLimit.noncompact (hr : RealLimit c) : ¬ CompactSpace (space c).M := by
  let _ := hr.connected
  have hpeak : 0 < (family c).scalar 0 (space c).basepoint := zero_lt_one.trans_eq hr.marked.symm
  exact Reduction.not_compact_of_scalar hr.solution (fun x => (hr.scalar 0 x).1) hpeak

end Eternal
end AncientKRF
