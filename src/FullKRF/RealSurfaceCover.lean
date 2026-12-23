import FullKRF.RealHomothetic
import FullKRF.RealFlatFlow
import FullKRF.RealSurfaceFlow
import FullKRF.RealThree

/-! # Theorems 1.2, 2.10 and 2.15 through dimension two -/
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

variable [ConnectedSpace M]
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem RealSurface.classification (h : RealKappa F κ) (hd : n = 2) (hn : Nonflat F) :
    ∃ P : RealFlowCover F, P.k = n ∧ P.m = 0 := by
  obtain ⟨_,T,hT,q,hq,hc,hu,hi⟩ := RealSurface.round h hd hn
  obtain ⟨N,e,he⟩ := round_factor.{u} (k := 2) (by decide)
  obtain ⟨d,hg⟩ := compact_coords N e he
  let p : N.total 0 → M := q ∘ d
  have hp : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 0)) (𝓡 n) ∞ p :=
    isLocalDiffeomorph_comp hq d.isLocalDiffeomorph
  have hs : Function.Surjective p := hu.comp d.surjective
  have hc' : IsCoveringMap p := hc.comp_homeomorph d.toHomeomorph
  apply RealFlowCover.of_compact_model hd.symm N hp hc' hs hT
  intro t ht x v w
  rw [← hg,localPullMetric_inner,pullbackMetricCross_inner]
  unfold p
  rw [mfderiv_comp x (hq.contMDiff.mdifferentiableAt (by simp))
    (d.contMDiff.mdifferentiableAt (by simp))]
  change (F.S.metric t).inner (q (d x))
    (mfderiv (𝓡 2) (𝓡 n) q (d x) (mfderiv ((𝓡 2).prod (𝓡 0)) (𝓡 2) d x v))
    (mfderiv (𝓡 2) (𝓡 n) q (d x) (mfderiv ((𝓡 2).prod (𝓡 0)) (𝓡 2) d x w)) = _
  rw [hi t ht,roundSphereShrinkerMetric,scaleMetric_inner,
    roundSphereShrinkerRadius_sq (by decide : 2 ≤ 2)]
  norm_num
  ring

theorem RealKappa.classify_le_two (h : RealKappa F κ) (hd : n ≤ 2) :
    Nonempty (RealFlowCover F) := by
  by_cases hn : Nonflat F
  · exact ⟨(RealSurface.classification h (le_antisymm hd hn.two_le) hn).choose⟩
  exact ⟨(theorem_1_2_flat h.nc hn).choose⟩

theorem theorem_1_2_le_two (hp : WeakPIC2 F) (hi : F.IsTypeI) (hc : F.Noncollapsed κ)
    (hd : n ≤ 2) : Nonempty (RealFlowCover F) :=
  (realKappa_of_typeI hp hi hc).classify_le_two hd

theorem theorem_2_10_le_two [CompactSpace M] (h : RealKappa F κ) (hd : n ≤ 2) :
    ∃ P : RealFlowCover F, P.k = n ∧ P.m = 0 := by
  by_cases hn : Nonflat F
  · exact RealSurface.classification h (le_antisymm hd hn.two_le) hn
  have hz := FlatModel.compact_dim h.nc hn
  obtain ⟨P,hk,_⟩ := theorem_1_2_flat h.nc hn
  have hdim := P.dim
  exact ⟨P,hk.trans hz.symm,by omega⟩

theorem theorem_2_15_le_two (h : RealKappa F κ) (hm : ¬ CompactSpace M) (hd : n ≤ 2) (p : M) :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓡 n,𝓡 n⟯ M, e 0 = p ∧
      ∀ t ≤ 0, pullbackMetricCross (F.S.metric t) e = euclideanMetric := by
  apply FlatModel.global h.nc _ p
  intro hn
  exact hm (RealSurface.round h (le_antisymm hd hn.two_le) hn).1

end Paper
end AncientKRF
end
