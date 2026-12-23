/-
Adapted from DifferentialGeometry v1.0.0,
Geometry/Curvature/CurvatureOperator/Derivatives/LocalPullback.lean.
Copyright 2026 The DifferentialGeometry contributors. Apache-2.0.
Modified to prove naturality for the four slots of the curvature tensor.
See DifferentialGeometry-LICENSE and DifferentialGeometry-NOTICE.
-/
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Cross

noncomputable section
namespace AncientKRF
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature Set
open scoped Manifold ContDiff

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

theorem tensor_local_pullback
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (Phi : PartialDiffeomorph I I M N ∞) (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) ⊆ Phi.source)
    (hmet : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (Phi x) (mfderiv I I (Phi : M → N) x v)
        (mfderiv I I (Phi : M → N) x w)) (x : U)
    (a b d e₀ : TangentSpace I (x : M)) :
    metricRm04StandardAt g (x : M) a b d e₀ =
      metricRm04StandardAt h (Phi (x : M))
        (mfderiv I I (Phi : M → N) (x : M) a) (mfderiv I I (Phi : M → N) (x : M) b)
        (mfderiv I I (Phi : M → N) (x : M) d) (mfderiv I I (Phi : M → N) (x : M) e₀) := by
  let V : TopologicalSpace.Opens N :=
    ⟨(Phi : M → N) '' (U : Set M), image_opens_isOpen Phi hU⟩
  let e : U ≃ₘ⟮I, I⟯ V := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Phi hU
  have heq : g.restrictOpen U = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (h.restrictOpen V) e := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner,
      SmoothRiemannianMetric.restrictOpen_inner]
    have hv := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU y v
    have hw := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU y w
    exact (hmet y y.property v w).trans
      (congrArg₂ (fun v' w' => h.inner (Phi (y : M)) v' w') hv hw).symm
  have h1 := metricRm04StandardAt_restrictOpen g U x a b d e₀
  rw [heq, metricRm04Standard_pullbackCross (h.restrictOpen V) e x a b d e₀, metricRm04StandardAt_restrictOpen h V (e x)] at h1
  simp only [mfderiv_subtype_val_apply] at h1
  have he (v : TangentSpace I x) :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU x v
  rw [mfderiv_subtype_val_apply (I := I) U x a, mfderiv_subtype_val_apply (I := I) U x b,
    mfderiv_subtype_val_apply (I := I) U x d, mfderiv_subtype_val_apply (I := I) U x e₀,
    he a, he b, he d, he e₀] at h1
  exact h1.symm

end AncientKRF
