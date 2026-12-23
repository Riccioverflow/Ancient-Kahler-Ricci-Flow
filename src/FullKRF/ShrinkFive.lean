import FullKRF.PicPositiveFive
import FullKRF.ShrinkFour

/-! # Shrinker and limit classifications through dimension five including noncompact dimension six -/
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

open Isotropic Isotropic.Deform Isotropic.Deform.Jacobi

theorem CompactShrink.Obstruction.six_le {C : CompactShrink.{u} n} (h : C.Obstruction) :
    6 ≤ n := by
  by_contra! hn
  have hh := h.five_le
  let : NeZero n := ⟨by omega⟩
  obtain ⟨x,u,v,hb,hz,_⟩ := h.null
  have hp : ParallelNull C.g := by
    intro γ hγ b hb
    exact shrinker_parallel_null C.soliton C.pic hγ hb
  have hr : AllNullRows C.g := fun _ _ _ => shrinker_null C.soliton C.pic
  exact (strict_of_positive_five hp hr C.pic h.positive (by omega) x u v hb).ne' hz

theorem CompactShrink.symmetric_le_five (C : CompactShrink.{u} n) (hd : n ≤ 5) :
    GlobalSymmetry C.g := by
  by_contra hn
  obtain ⟨k,hk,A,hA⟩ := C.obstruction hn
  exact (Nat.not_succ_le_self 5) (hA.six_le.trans (hk.trans hd))

variable [ConnectedSpace M] {f : C^∞⟮𝓡 n,M;ℝ⟯}

theorem lemma_2_3_le_five (h : RicciShrinker G f) (hp : ∀ x, PIC2 (paperRm G x))
    (hd : n ≤ 5) : ∃ Q : RealPresentation G, Centered Q f := by
  rcases lemma_2_3_or_obstruction h hp with hh | ⟨k,hk,C,hC⟩
  · exact hh
  exact False.elim ((Nat.not_succ_le_self 5) (hC.six_le.trans (hk.trans hd)))

theorem lemma_2_3_noncompact_le_six (h : RicciShrinker G f)
    (hp : ∀ x, PIC2 (paperRm G x)) (hn : ¬ CompactSpace M) (hd : n ≤ 6) :
    ∃ Q : RealPresentation G, Q.k < n ∧ Centered Q f := by
  obtain ⟨P⟩ := h.cover_splitting hp
  have hk := P.k_lt hn
  have hs := P.C.symmetric_le_five (by omega)
  have he := P.C.einstein_of_constant hs.parallel.scalar_constant
  exact ⟨P.toPresentation hs he,hk,P.centered hs he⟩

open RealBackward
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem lemma_2_9_ii_le_five (hd : n ≤ 5 ∨ (n ≤ 6 ∧ ¬ CompactSpace M))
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
  have h₆ := hC.six_le
  rcases hd with hd | ⟨hd,hnc⟩
  · omega
  have := hk' hnc
  omega

end Paper
end AncientKRF
end
