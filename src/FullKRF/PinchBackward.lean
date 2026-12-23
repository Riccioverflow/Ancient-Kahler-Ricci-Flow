import FullKRF.PinchForward
import FullKRF.RealModuliLimit
import FullKRF.RealTransfer
import FullKRF.ModelScalar

/-! # Pinching of every negative slice from the compact backwards limit in dimension three -/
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
open RealBackward DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Metric.Convergence
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
variable {δ : ℝ}

omit [SigmaCompactSpace M] in
theorem Pinched.pull {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] (h : Pinched G δ)
    (e : N ≃ₘ⟮𝓡 n,𝓡 n⟯ M) : Pinched (pullbackMetricCross G e) δ := by
  have he : localPullMetric G e e.isLocalDiffeomorph = pullbackMetricCross G e := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner]
    rfl
  intro x v
  have hs := metricScalarAt_localPull G e e.isLocalDiffeomorph x
  rw [he] at hs
  rw [hs,pullbackMetricCross_inner,ricciTensor_pullbackMetricCross]
  exact h _ _

variable [SimplyConnectedSpace M] [CompactSpace M]

theorem pinched_at_large_scales [NeZero n] [T2Space (TangentBundle (𝓡 n) M)]
    {B : Train F κ} (c : Seed B) (h : ModuliLimit c) (hd : n = 3)
    (hp : 0 < δ) (hlt : δ < 1/3) :
    ∀ᶠ i in atTop, Pinched (F.S.metric (-B.T (index c i))) δ := by
  let : CompactSpace (space c).M := compact_moving_limit c (by omega)
  have hdif := diffeo_of_compact_limit c inferInstance
  obtain ⟨_,d,_⟩ := hdif.exists
  let : SimplyConnectedSpace (space c).M :=
    d.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
  have hm : InRealModuli (metric c 0) κ := by
    have hm := h.2.2.1
    change InRealModuli (metric c (-1+1)) κ at hm
    rwa [neg_add_cancel] at hm
  obtain ⟨P⟩ := hm.quotient
  have he := P.compact_factor.2
  have hs (x : (space c).M) : metricScalarAt (metric c 0) x = 3/2 := by
    rw [P.scalar,P.compact_iso.1.trans hd]
    norm_num
  obtain ⟨g,hg,hinner⟩ := diagonal_models c 0 zero_lt_one
  have hu := pinched_of_limit (hg univ isCompact_univ 2) (fun x v => he x v v) hs hp hlt
  filter_upwards [hu,hinner univ isCompact_univ,hdif] with i hi hi' hi''
  obtain ⟨e,he⟩ := hi''
  obtain ⟨U,_,hU,hg'⟩ := hi'
  have hi0 : pullbackMetricCross ((B.term (index c i)).metric 0) e = g i := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [pullbackMetricCross_inner,he]
    exact (hg' x (hU (mem_univ x)) v w).symm
  have hrev := hi.pull e.symm
  rw [← hi0,pullbackMetricCross_trans,Diffeomorph.symm_trans_self,pullbackMetricCross_refl,
    Train.term,F.dilate_metric,zero_sub,mul_neg_one,pinched_scale] at hrev
  exact hrev

theorem pinched_before (h : RealKappa F κ) (hi : F.IsTypeI) (hn : Nonflat F)
    (hd : n = 3) (hp : 0 < δ) (hlt : δ < 1/3) (ht : t < 0) :
    Pinched (F.S.metric t) δ := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨N,hp',hu,hnz,htan,c,hc⟩ :=
    lemma_2_9_ii_low (Or.inl hd.le) h hi hn p _ tendsto_natCast_atTop_atTop
  let B := train h hi hp' hu (fun _ => p)
  have hg : Tendsto (fun i => B.T (index c i)) atTop atTop :=
    B.large.comp (increasing c).tendsto_atTop
  obtain ⟨i,hi',hi''⟩ := ((pinched_at_large_scales c hc hd hp hlt).and
    (hg.eventually (eventually_gt_atTop (-t)))).exists
  exact hi'.forward hd hlt (neg_lt.mp hi'') ht

end Paper
end AncientKRF
end
