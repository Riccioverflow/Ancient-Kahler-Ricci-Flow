import FullKRF.RealModuli
import DifferentialGeometry.Topology.Covering.SimplyConnected

/-! # Removing the deck group and the zero-dimensional Euclidean factor -/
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
namespace RealPresentation
omit [SigmaCompactSpace M] [T2Space M]
variable [SimplyConnectedSpace M] (P : RealPresentation G)

theorem trivial_cover :
    ∃ e : P.N.total P.m ≃ₘ⟮(𝓡 P.k).prod (𝓡 P.m),𝓡 n⟯ M,
      (∀ x, e x = P.projection x) ∧ pullbackMetricCross G e = P.N.bar P.m := by
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) _
  let : SimplyConnectedSpace (P.N.total P.m) := P.simply
  let e := P.cover.diffeomorphSc P.localD
  have he : ⇑e = P.projection := P.cover.coe_diffeomorph_sc _
  refine ⟨e,congrFun he,?_⟩
  rw [← P.pull]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [pullbackMetricCross_inner,localPullMetric_inner,he]

theorem compact_iso [CompactSpace M] :
    P.k = n ∧ ∃ e : P.N.X ≃ₘ⟮𝓡 P.k,𝓡 n⟯ M, pullbackMetricCross G e = P.N.g := by
  obtain ⟨e,_,he⟩ := P.trivial_cover
  have hm : P.m = 0 := by
    by_contra hn
    let : NeZero P.m := ⟨hn⟩
    let q : M → EuclideanSpace ℝ (Fin P.m) := Prod.snd ∘ e.symm
    have hq : Continuous q := continuous_snd.comp e.symm.continuous
    have hs : Function.Surjective q := by
      intro v
      obtain ⟨x⟩ := (inferInstance : Nonempty P.N.X)
      exact ⟨e (x,v),by simp [q]⟩
    have hc := isCompact_range hq
    rw [hs.range_eq] at hc
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace
      (EuclideanSpace ℝ (Fin P.m)))) (isCompact_univ_iff.mp hc)
  let : Subsingleton (EuclideanSpace ℝ (Fin P.m)) := by rw [hm]; infer_instance
  let p : P.N.total P.m ≃ₘ⟮(𝓡 P.k).prod (𝓡 P.m),𝓡 P.k⟯ P.N.X :=
    { toFun := Prod.fst
      invFun := fun v => (v,0)
      left_inv := fun x => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_fst
      contMDiff_invFun := contMDiff_id.prodMk contMDiff_const }
  have hg : pullbackMetricCross P.N.g p = P.N.bar P.m := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [RealFactor.bar,SmoothRiemannianMetric.prod_inner,
      show v.2 = 0 from Subsingleton.elim (α := EuclideanSpace ℝ (Fin P.m)) _ _,
      map_zero,zero_apply,add_zero]
    change P.N.g.inner x.1
        (mfderiv ((𝓡 P.k).prod (𝓡 P.m)) (𝓡 P.k) Prod.fst x v)
        (mfderiv ((𝓡 P.k).prod (𝓡 P.m)) (𝓡 P.k) Prod.fst x w) = _
    rw [mfderiv_fst]
    rfl
  refine ⟨by simpa only [hm,Nat.add_zero] using P.dim,p.symm.trans e,?_⟩
  rw [← pullbackMetricCross_trans,he,← hg,pullbackMetricCross_trans,
    Diffeomorph.symm_trans_self,pullbackMetricCross_refl]
end RealPresentation

end Paper
end AncientKRF
end
