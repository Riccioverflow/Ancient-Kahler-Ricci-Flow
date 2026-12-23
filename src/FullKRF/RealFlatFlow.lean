import FullKRF.RealFlowCover
import FullKRF.RealFlatModel
import FullKRF.GaussianCover

/-! # The flat case of the real flow classification -/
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

open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
variable [ConnectedSpace M]

theorem FlatModel.global (hc : F.Noncollapsed κ) (hf : ¬ Nonflat F) (p : M) :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓡 n,𝓡 n⟯ M, e 0 = p ∧
      ∀ t ≤ 0, pullbackMetricCross (F.S.metric t) e = euclideanMetric := by
  have hz (t : ℝ) (ht : t ≤ 0) (x : M) : metricRm04At (F.S.metric t) x = 0 :=
    Classical.byContradiction (fun he => hf ⟨t,ht,x,he⟩)
  have model : ∃ e : EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓡 n,𝓡 n⟯ M, e 0 = p ∧
      pullbackMetricCross (F.S.metric 0) e = euclideanMetric := by
    by_cases hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 0
    · exact Whole.point_model (F.S.metric 0) hd p
    let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨hd⟩
    let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
    let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
    exact FlatModel.euclidean_model (F.complete 0 le_rfl) (hc 0 le_rfl) (hz 0 le_rfl) p
  obtain ⟨e,he,hm⟩ := model
  exact ⟨e,he,fun t ht => by rw [FlatModel.static hz ht,hm]⟩

theorem FlatModel.compact_dim [CompactSpace M] (hc : F.Noncollapsed κ) (hf : ¬ Nonflat F) :
    n = 0 := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨e,_,_⟩ := FlatModel.global hc hf p
  by_contra hn
  let : NeZero n := ⟨hn⟩
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace
    (EuclideanSpace ℝ (Fin n)))) e.symm.toHomeomorph.compactSpace

/-- The flat case of Theorem 1.2, in arbitrary dimension. -/
theorem theorem_1_2_flat (hc : F.Noncollapsed κ) (hf : ¬ Nonflat F) :
    ∃ P : RealFlowCover F, P.k = 0 ∧ Subsingleton (coveringDeckGroup P.projection) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨e,_,hm⟩ := FlatModel.global hc hf p
  have he : pullbackMetricCross euclideanMetric e.symm = F.S.metric 0 := by
    rw [← hm 0 le_rfl,pullbackMetricCross_trans,Diffeomorph.symm_trans_self,
      pullbackMetricCross_refl]
  obtain ⟨P,hk,hs⟩ := presentation_of_euclidean e.symm he
  refine ⟨⟨P.toSymmetricCover,P.finite,?_⟩,hk,hs⟩
  intro t ht x v w
  have hz (s : ℝ) (hs : s ≤ 0) (z : M) : metricRm04At (F.S.metric s) z = 0 :=
    Classical.byContradiction (fun he => hf ⟨s,hs,z,he⟩)
  have ha : localPullMetric (F.S.metric t) P.projection P.localD = P.N.bar P.m := by
    rw [FlatModel.static hz ht,P.pull]
  let : Subsingleton (EuclideanSpace ℝ (Fin P.k)) := by rw [hk]; infer_instance
  change (localPullMetric (F.S.metric t) P.projection P.localD).inner x v w =
    P.N.g.inner x.1 v.1 w.1 - 2*t * ricciTensor P.N.g x.1 v.1 w.1 +
      (euclideanMetric (E := EuclideanSpace ℝ (Fin P.m))).inner x.2 v.2 w.2
  rw [ha,RealFactor.bar,SmoothRiemannianMetric.prod_inner,P.N.einstein,
    show v.1 = 0 from Subsingleton.elim (α := EuclideanSpace ℝ (Fin P.k)) _ _,
    map_zero,zero_apply,mul_zero,mul_zero,sub_zero]

end Paper
end AncientKRF
end
