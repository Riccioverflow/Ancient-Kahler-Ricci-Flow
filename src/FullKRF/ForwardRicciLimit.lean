import FullKRF.ForwardCharts
import KRFFactor.UniformRicci

/-! # Ricci convergence at a fixed point of the comparison chart -/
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
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

namespace Forward
variable [T2Space (TangentBundle (𝓡 n) M)]
variable {B : Samples n M}
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.RicciFlow.Compactness.Fields


omit [SigmaCompactSpace M] [T2Space (TangentBundle (𝓡 n) M)] in
theorem chart_ricci {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] (g : SmoothRiemannianMetric (𝓡 n) M)
    (h : SmoothRiemannianMetric (𝓡 n) N)
    (Phi : PartialDiffeomorph (𝓡 n) (𝓡 n) M N ∞) (U : Opens M) (hU : (U : Set M) ⊆ Phi.source)
    (hinner : ∀ y ∈ U, ∀ v w : TangentSpace (𝓡 n) y,
      g.inner y v w = h.inner (Phi y) (mfderiv (𝓡 n) (𝓡 n) Phi y v) (mfderiv (𝓡 n) (𝓡 n) Phi y w))
    {x : M} (hx : x ∈ U) (v : TangentSpace (𝓡 n) x) :
    ricciTensor g x v v =
      ricciTensor h (Phi x) (mfderiv (𝓡 n) (𝓡 n) Phi x v) (mfderiv (𝓡 n) (𝓡 n) Phi x v) := by
  let xu : U := ⟨x, hx⟩
  have hval := isLocalDiffeomorph_subtype_val (I := (𝓡 n)) U
  have hPhi : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (fun y : U => Phi y) :=
    isLocalDiffeomorph_restrict_open U (fun y => ⟨Phi, hU y.property, fun _ _ => rfl⟩)
  have hd (y : U) (v : TangentSpace (𝓡 n) y) :
      mfderiv (𝓡 n) (𝓡 n) (fun z : U => Phi z) y v = mfderiv (𝓡 n) (𝓡 n) Phi (y : M) v := by
    have hmd := (Phi.contMDiffOn_toFun.contMDiffAt
      (Phi.open_source.mem_nhds (hU y.property))).mdifferentiableAt (by simp)
    change mfderiv (𝓡 n) (𝓡 n) ((Phi : M → N) ∘ (Subtype.val : U → M)) y v = _
    have hc := mfderiv_comp_apply y hmd
      ((contMDiff_subtype_val (I := 𝓡 n) (U := U) (n := ∞)).mdifferentiableAt (by simp)) v
    simp only [mfderiv_subtype_val_apply] at hc
    exact hc
  have hg : g.restrictOpen U = localPullMetric g (Subtype.val : U → M) hval := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [localPullMetric_inner, SmoothRiemannianMetric.restrictOpen_inner,
      mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
  have hh : g.restrictOpen U = localPullMetric h (fun y : U => Phi y) hPhi := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [localPullMetric_inner, SmoothRiemannianMetric.restrictOpen_inner, hd, hd]
    exact hinner y y.property v w
  have hr : ricciTensor (g.restrictOpen U) xu v v = ricciTensor g x v v := by
    rw [hg,ricciTensor_localPull,mfderiv_subtype_val_apply]
  rw [← hr,hh,ricciTensor_localPull,hd]

namespace Extract
variable (c : Extract B)

theorem ricci_converges (ht : t ≤ 0) (x : c.P.M) (v : TangentSpace (𝓡 n) x) :
    Tendsto (fun i =>
      let D := mfderiv (𝓡 n) (𝓡 n) (c.map i) x
      ricciTensor ((B.flow (c.index i)).S.metric t) (c.map i x) (D v) (D v))
      atTop (𝓝 (ricciTensor (c.S.metric t) x v v)) := by
  obtain ⟨G,hG,hp⟩ := c.metrics ht
  let g := c.S.metric t
  suffices hh : Tendsto (fun i => ricciTensor (G i) x v v) atTop (𝓝 (ricciTensor g x v v)) by
    refine hh.congr' ?_
    filter_upwards [hp {x} isCompact_singleton] with i hi
    obtain ⟨U,hU,hs,he⟩ := hi
    exact chart_ricci (G i) ((B.flow (c.index i)).S.metric t) (c.chart i) U hs he
      (hU (mem_singleton x)) v
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let A : ℝ := 240 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * g.inner x v v
  have ha : 0 ≤ A := mul_nonneg (by positivity) (metric_inner_self_nonneg _ _ _)
  let δ := min (1/2:ℝ) (ε/(A+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ := (le_div_iff₀ (by positivity : (0:ℝ) < A+1)).mp
    (show δ ≤ ε/(A+1) from min_le_right _ _)
  obtain ⟨N,hN⟩ := hG {x} isCompact_singleton 2 δ hδ
  refine ⟨N,fun i hi => ?_⟩
  have hd := abs_ricci_difference_bound_of_small_metric_derivatives (G i) g x δ
    (min_le_left _ _) (fun k hk =>
      (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup
        isCompact_singleton hk (G i) g g (mem_singleton x)).trans (hN i hi).le) v v
  rw [mul_assoc,Real.mul_self_sqrt (metric_inner_self_nonneg _ _ _)] at hd
  rw [Real.dist_eq]
  unfold A at h₁
  linarith only [hd,hδ,h₁]

end Extract
end Forward

end Paper
end AncientKRF
end
