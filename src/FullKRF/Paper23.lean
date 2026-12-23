import FullKRF.PicComparisonContact
import FullKRF.PicComparisonSlope
import FullKRF.PicComparisonExistence
import FullKRF.ShrinkObstructionRicci
import FullKRF.ShrinkFive
import FullKRF.RealEarlyAlternative

/-! # Weak PIC₂ shrinkers and the unrestricted backward limit in Lemmas 2.3 and 2.9(ii) -/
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

open Isotropic Isotropic.Deform Isotropic.Deform.Jacobi Symmetry

theorem parallel_of_einstein_pic [CompactSpace M] [ConnectedSpace M] [NeZero n]
    {c : ℝ} (hc : RiemannianMetricComplete G) (he : TwoPlanes.Einstein G c) (h : 0 < c)
    (hp : ∀ x, PIC2 (paperRm G x)) (hn : ParallelNull G) : ParallelCurvature G := by
  obtain ⟨C⟩ := Comparison.reference_exists hc he h hp hn
  exact Comparison.Reference.parallel_of_transport (C.contact hc).carries hc

theorem CompactShrink.no_obstruction (C : CompactShrink.{u} n) : ¬ C.Obstruction := by
  intro h
  have hd := h.high
  let : NeZero n := ⟨by omega⟩
  apply h.varies
  refine parallel_of_einstein_pic C.soliton.complete (c := 1/2) h.einstein
    (by norm_num) C.pic ?_
  intro γ hγ b hb
  exact shrinker_parallel_null C.soliton C.pic hγ hb

theorem CompactShrink.symmetric (C : CompactShrink.{u} n) : GlobalSymmetry C.g := by
  by_contra hn
  obtain ⟨k,_,A,hA⟩ := C.obstruction hn
  exact A.no_obstruction hA

theorem RealLeaf.Obstruction.strict {P : RealLeaf.{u} n}
    (h : P.Obstruction) (ht : t < 0) : StrictPIC2 (P.flow.S.metric t) := by
  by_contra hn
  obtain ⟨_,_,A,hA⟩ := h.shrink_of_null ht hn
  exact A.no_obstruction hA

variable [ConnectedSpace M] {f : C^∞⟮𝓡 n,M;ℝ⟯}

theorem lemma_2_3 (h : RicciShrinker G f) (hp : ∀ x, PIC2 (paperRm G x)) :
    ∃ Q : RealPresentation G, Centered Q f := by
  rcases lemma_2_3_or_obstruction h hp with hh | ⟨k,_,C,hC⟩
  · exact hh
  exact False.elim (C.no_obstruction hC)

theorem lemma_2_3_noncompact (h : RicciShrinker G f)
    (hp : ∀ x, PIC2 (paperRm G x)) (hn : ¬ CompactSpace M) :
    ∃ Q : RealPresentation G, Q.k < n ∧ Centered Q f := by
  obtain ⟨P⟩ := h.cover_splitting hp
  have hs := P.C.symmetric
  have he := P.C.einstein_of_constant hs.parallel.scalar_constant
  exact ⟨P.toPresentation hs he,P.k_lt hn,P.centered hs he⟩

open RealBackward
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem lemma_2_9_ii
    (h : RealKappa F κ) (hi : F.IsTypeI) (hn : Nonflat F)
    (p : M) (T : ℕ → ℝ) (ht : Tendsto T atTop atTop) :
    ∃ (N : ℕ) (hp : ∀ i : ℕ, 0 < T (i+N))
      (hu : Tendsto (fun i : ℕ => T (i+N)) atTop atTop)
      (_hn : NeZero n) (_htan : T2Space (TangentBundle (𝓡 n) M))
      (c : Seed (train h hi hp hu (fun _ => p))),
      ModuliLimit c := by
  obtain ⟨N,hp,hu,hnz,htan,c,_,_,hh⟩ := lemma_2_9_ii_alternative h hi hn p T ht
  refine ⟨N,hp,hu,hnz,htan,c,?_⟩
  rcases hh with hc|⟨k,hk,hk',C,hC⟩
  · exact hc
  exact False.elim (C.no_obstruction hC)

end Paper
end AncientKRF
end
