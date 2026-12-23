import FullKRF.RoundProfile
import FullKRF.ShrinkAlternative
import FullKRF.ThreeCompact

/-! # What remains of the compact Type-I classification after the round case -/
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
open RealBackward DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

def HasComplexNullPlane (G : SmoothRiemannianMetric (𝓡 n) M) :=
  ∃ x : M, ∃ u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x, Balanced G u v ∧
    sec G u v = 0 ∧ ∀ a b, extendCurvature (paperRm G x) (starVec u) (starVec v) a b = 0

variable [ConnectedSpace M] [CompactSpace M]

theorem null_plane_of_unclassified [NeZero n] [T2Space (TangentBundle (𝓡 n) M)]
    {B : Train F κ} (c : Seed B) (h : LimitShrinker ((limit c).metric (-1)) κ)
    (hf : ¬ ∃ P : RealFlowCover F, P.k = n ∧ P.m = 0) :
    4 ≤ n ∧ HasComplexNullPlane ((limit c).metric (-1)) := by
  have hd : 3 < n := lt_of_not_ge (mt (theorem_2_10_le_three B.sol B.decay) hf)
  let : ConnectedSpace (space c).M := c.targetConn
  have hh := mt (theorem_2_10_strict_limit c h (by omega)) hf
  unfold StrictPIC2 at hh
  push Not at hh
  obtain ⟨x,u,v,hu,hz⟩ := hh
  have he := hz.antisymm (sec_nonneg (h.pic x) u v)
  obtain ⟨_,hs⟩ := h.potential
  exact ⟨hd,x,u,v,hu,he,shrinker_null hs h.pic he⟩

theorem theorem_2_10_alternative (h : RealKappa F κ) (hi : F.IsTypeI) :
    (∃ P : RealFlowCover F, P.k = n ∧ P.m = 0) ∨
    (4 ≤ n ∧ ¬ ParallelCurvature (F.S.metric 0) ∧
      ∀ (p : M) (T : ℕ → ℝ), Tendsto T atTop atTop →
      ∃ (N : ℕ) (hp : ∀ i : ℕ, 0 < T (i+N))
        (hu : Tendsto (fun i : ℕ => T (i+N)) atTop atTop)
        (_hn : NeZero n) (_htan : T2Space (TangentBundle (𝓡 n) M))
        (c : Seed (train h hi hp hu (fun _ => p))),
        CompleteLimit c ∧
        (let _ : ConnectedSpace (space c).M := c.targetConn
         SelfSimilarLimit (limit c) κ) ∧
        HasComplexNullPlane ((limit c).metric (-1))) := by
  by_cases hf : ∃ P : RealFlowCover F, P.k = n ∧ P.m = 0
  · exact Or.inl hf
  have hd : 3 < n := lt_of_not_ge (mt (theorem_2_10_le_three h hi) hf)
  refine Or.inr ⟨hd,?_,?_⟩
  · intro hg
    obtain ⟨P⟩ := h.flow_iff_parallel.mpr hg
    have hm := P.compact_iff.mp inferInstance
    have he := P.dim
    exact hf ⟨P,by omega,hm⟩
  intro p T ht
  obtain ⟨y,hy⟩ := (h.nc 0 le_rfl).exists_positive
    (by rw [finrank_euclideanSpace_fin]; omega)
  have hn : Nonflat F := ⟨0,le_rfl,y,fun hz => hy.ne'
    (metricScalarAt_eq_zero_of_metricRm04At_eq_zero _ _ hz)⟩
  obtain ⟨N,hp,hu,hnz,htan,c,hc,hs⟩ := lemma_2_9_ii_self_similar h hi hn p T ht
  let : ConnectedSpace (space c).M := c.targetConn
  change SelfSimilarLimit (limit c) κ at hs
  exact ⟨N,hp,hu,hnz,htan,c,hc,hs,(null_plane_of_unclassified c hs.reference hf).2⟩

end Paper
end AncientKRF
end
