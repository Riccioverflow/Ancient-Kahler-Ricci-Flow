import FullKRF.ModelPositive
import FullKRF.ModelMinimum
import DifferentialGeometry.Geometry.Curvature.RicciPullback

/-! # Ricci nonnegativity and canonical evolution on the whole model -/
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

variable {m : ℕ}

theorem KahlerPresentation.affine (D : KahlerPresentation F J m) : AffineEvolution F := by
  intro t ht x v w
  obtain ⟨p,rfl⟩ := D.e.surjective x
  obtain ⟨u,rfl⟩ := (D.e.mfderivToContinuousLinearEquiv (by simp) p).surjective v
  obtain ⟨z,rfl⟩ := (D.e.mfderivToContinuousLinearEquiv (by simp) p).surjective w
  have hi (s : ℝ) (hs : s ≤ 0) :
      (F.S.metric s).inner (D.e.toEquiv p) (D.e.mfderivToContinuousLinearEquiv (by simp) p u)
        (D.e.mfderivToContinuousLinearEquiv (by simp) p z) =
        (D.A.flow.S.metric s).inner p.1 u.1 z.1 +
          euclideanMetric.inner p.2 u.2 z.2 :=
    (pullbackMetricCross_inner (F.S.metric s) D.e p u z).symm.trans (by
      rw [D.metric s hs,SmoothRiemannianMetric.prod_inner])
  have hr := ricciTensor_pullbackMetricCross (F.S.metric 0) D.e p u z
  rw [D.metric 0 le_rfl,ricciTensor_productMetric,euclideanMetric_ricciTensor,add_zero] at hr
  rw [hi t ht,hi 0 le_rfl,D.A.canonical t ht,hr]
  change _ - _ * _ * _ + _ = _ + _ - _ * _ *
      ricciTensor (F.S.metric 0) (D.e p) (mfderiv _ _ D.e p u) (mfderiv _ _ D.e p z)
  ring

theorem InKahlerModels.ricci (h : InKahlerModels G J m κ) (x : M)
    (v : TangentSpace (𝓡 n) x) : 0 ≤ ricciTensor G x v v := by
  obtain ⟨_,F,rfl,_,_,⟨D⟩⟩ := h
  simpa only [metricRicciAt_apply_eq_ricciTensor] using D.affine.nonneg 0 le_rfl x v

theorem InKahlerModels.connected (h : InKahlerModels G J m κ) : ConnectedSpace M := by
  obtain ⟨_,F,_,_,_,⟨D⟩⟩ := h
  exact Function.Surjective.connectedSpace (f := ⇑D.e) D.e.surjective D.e.continuous

end Paper
end AncientKRF
end
