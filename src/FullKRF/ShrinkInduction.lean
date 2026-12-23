import FullKRF.ShrinkFactors
import FullKRF.ShrinkStrict
import FullKRF.ShrinkLiftComplex

/-! # Reduction of Lemma 2.3 to a single nonsymmetric irreducible compact factor -/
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

open Isotropic Isotropic.Deform Symmetry
namespace CompactShrink

theorem dimension (C : CompactShrink.{u} n) (hn : 0 < n) : 2 ≤ n := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty C.X)
  by_contra! hd
  exact (C.scal_pos x).ne' (metricScalarAt_eq_zero_of_finrank_le_one C.g
    (by rw [finrank_euclideanSpace_fin]; omega) x)

theorem symmetric_low (C : CompactShrink.{u} n) (hd : n ≤ 3) : GlobalSymmetry C.g := by
  obtain ⟨Q⟩ := lemma_2_3_le_three C.soliton hd
  exact Q.compact_factor.1

theorem symmetric_reducible (C : CompactShrink.{u} n) (hd : n ≤ 5)
    (hr : ¬ NoCompactSplit C.g) : GlobalSymmetry C.g := by
  obtain ⟨l,m,hl,hm,A,B,⟨D⟩⟩ := C.factors hr
  have ha := A.dimension hl
  have hb := B.dimension hm
  have he := D.dim
  exact D.symmetric (A.symmetric_low (by omega)) (B.symmetric_low (by omega))

def NullPlane (C : CompactShrink.{u} n) :=
  ∃ x, ∃ u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x, Balanced C.g u v ∧
    sec C.g u v = 0 ∧ ∀ a b, extendCurvature (paperRm C.g x) (starVec u) (starVec v) a b = 0

theorem null_of_failure (C : CompactShrink.{u} n) (hs : ¬ GlobalSymmetry C.g) :
    C.NullPlane := by
  have hd : 3 < n := lt_of_not_ge (mt C.symmetric_low hs)
  let : NeZero n := ⟨by omega⟩
  have hh : ¬ StrictPIC2 C.g :=
    fun h => hs (C.symmetric_strict (by omega) (strict_iff.mpr h))
  unfold StrictPIC2 at hh
  push Not at hh
  obtain ⟨x,u,v,hu,hz⟩ := hh
  have he := hz.antisymm (sec_nonneg (C.pic x) u v)
  exact ⟨x,u,v,hu,he,shrinker_null C.soliton C.pic he⟩

structure Obstruction (C : CompactShrink.{u} n) : Prop where
  high : 4 ≤ n
  unsplit : NoCompactSplit C.g
  no_complex : ∀ K, ¬ IsKahler C.g K
  null : C.NullPlane
  varies : ¬ ParallelCurvature C.g

theorem obstruction (C : CompactShrink.{u} n) (hs : ¬ GlobalSymmetry C.g) :
    ∃ d ≤ n, ∃ A : CompactShrink.{u} d, A.Obstruction := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hr : NoCompactSplit C.g
    · exact ⟨n,le_rfl,C,lt_of_not_ge (mt C.symmetric_low hs),hr,
        fun _ h => hs (C.symmetric_kahler h),C.null_of_failure hs,
        fun h => hs (global_of_compact_parallel C.soliton.complete h)⟩
    obtain ⟨l,m,hl,hm,A,B,⟨D⟩⟩ := C.factors hr
    have he := D.dim
    by_cases ha : GlobalSymmetry A.g
    · obtain ⟨d,hd,h⟩ := ih m (by omega) B (fun hb => hs (D.symmetric ha hb))
      exact ⟨d,by omega,h⟩
    obtain ⟨d,hd,h⟩ := ih l (by omega) A ha
    exact ⟨d,by omega,h⟩

end CompactShrink

theorem lemma_2_3_or_obstruction [ConnectedSpace M] {f : C^∞⟮𝓡 n,M;ℝ⟯}
    (h : RicciShrinker G f) (hp : ∀ x, PIC2 (paperRm G x)) :
    (∃ Q : RealPresentation G, Centered Q f) ∨
      (∃ d ≤ n, ∃ C : CompactShrink.{u} d, C.Obstruction) := by
  obtain ⟨P⟩ := h.cover_splitting hp
  by_cases hs : GlobalSymmetry P.C.g
  · have he := P.C.einstein_of_constant hs.parallel.scalar_constant
    exact Or.inl ⟨P.toPresentation hs he,P.centered hs he⟩
  obtain ⟨d,hd,hc⟩ := P.C.obstruction hs
  have he := P.dim
  exact Or.inr ⟨d,by omega,hc⟩

end Paper
end AncientKRF
end
